module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Optimal verification of graph states: closure under 1-join

Combinatorial model of Dangniam–Han–Zhu (PRR 2, 043323, 2020).  A test `μ : V → Pauli`
measures every qubit in a Pauli basis.  It accepts the graph-basis state `|G_w⟩` iff `w` lies
in the `𝔽₂`-span `R_μ` of the rows `r_v(Z) = e_v`, `r_v(X) = A_v`, `r_v(Y) = A_v + e_v`.
A protocol `p` is a probability distribution on tests, and `acc A p w` is the eigenvalue of the
strategy `Ω = ∑ p_μ P_μ` on `|G_w⟩`.

* DHZ Conjecture 3 (X/Z only, `S = {X, Z}`; Conjecture 2 in the paper): every graph with an
  edge has a protocol with `acc w ≤ 1/2` for all `w ≠ 0` (spectral gap 1/2).
* DHZ Conjecture 2 (all Pauli bases, `S = {X, Y, Z}`; Conjecture 1 in the paper):
  `acc w ≤ 1/3` (spectral gap 2/3).

Main result `GSV.join_attains`: if `A₁` and `A₂` (marker vertex `none`, no loop at the marker,
marker not isolated) both attain the bound, then so does their 1-join `joinAdj A₁ A₂`, with the
explicit protocol `joinProt`.  The adjacency matrices are arbitrary `𝔽₂`-matrices (symmetry is
never used), so simple graphs are a special case.

Map to the paper (`paper/main.tex`): saturation lemma = `saturation`; lemma on row spaces of
glued tests = `rowSpace_join`, `mem_join`; inequality on `K₄` = `k4`; side constraints =
`acc_sv`, `block_le`, `side_facts`; relaxation = `accept_witness`, `acc_join_le`; conclusion of
the proof (Cases A, B, C) = `degen0`, `degen1`, `join_attains`.

Not formalized: the physical reduction (a Pauli test accepts `|G_w⟩` iff `w ∈ R_μ`), which is
taken as the definition here, and the corollaries (distance-hereditary graphs, prime minimal
counterexamples).

Checked with Lean 4 v4.36.0 and Mathlib tag `v4.36.0` (commit `fc4f59e5`): `lake build` in
this directory reports no errors, no warnings and no `sorry`; the `#print axioms` at the end
lists only `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section


open Finset

namespace GSV

inductive Pauli : Type
  | X | Y | Z
  deriving DecidableEq, Repr

instance : Fintype Pauli where
  elems := {Pauli.X, Pauli.Y, Pauli.Z}
  complete b := by cases b <;> decide

open Pauli

/-- Partner basis used when gluing the two markers. -/
def bar : Pauli → Pauli
  | X => Z
  | Z => X
  | Y => Y

open scoped Classical

/-! ### Small facts about `ZMod 2` and sums -/

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

@[simp] lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

lemma zmod2_aux (a b : ZMod 2) : a + b + a = b := by revert a b; decide

lemma zmod2_aux' (a b : ZMod 2) : a + b + b = a := by revert a b; decide

lemma univ_pauli : (Finset.univ : Finset Pauli) = {X, Y, Z} :=
  (Finset.eq_univ_of_forall fun b => by cases b <;> simp).symm

lemma sum_pauli (f : Pauli → ℚ) : ∑ b, f b = f X + f Y + f Z := by
  rw [univ_pauli, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton, add_assoc]

lemma univ_zmod2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by
  ext x; rcases zmod2_cases x with rfl | rfl <;> simp

lemma sum_zmod2 (f : ZMod 2 → ℚ) : ∑ a, f a = f 0 + f 1 := by
  rw [univ_zmod2]
  exact Finset.sum_pair (by decide)

lemma sum_perm4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (G : α → β → γ → δ → ℚ) :
    ∑ x, ∑ y, ∑ z, ∑ t, G x y z t = ∑ z, ∑ t, ∑ x, ∑ y, G x y z t := by
  calc ∑ x, ∑ y, ∑ z, ∑ t, G x y z t = ∑ x, ∑ z, ∑ y, ∑ t, G x y z t :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x, ∑ z, ∑ t, ∑ y, G x y z t :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ z, ∑ x, ∑ t, ∑ y, G x y z t := Finset.sum_comm
    _ = ∑ z, ∑ t, ∑ x, ∑ y, G x y z t := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma sum_perm4' {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (G : α → β → γ → δ → ℚ) :
    ∑ x, ∑ y, ∑ z, ∑ t, G x y z t = ∑ z, ∑ t, ∑ y, ∑ x, G x y z t := by
  rw [sum_perm4]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma le_sum_sum {f : Pauli → ZMod 2 → ℚ} (hf : ∀ b a, 0 ≤ f b a) (b : Pauli) (a : ZMod 2) :
    f b a ≤ ∑ b, ∑ a, f b a :=
  le_trans (Finset.single_le_sum (fun a _ => hf b a) (Finset.mem_univ a))
    (Finset.single_le_sum (fun b _ => Finset.sum_nonneg fun a _ => hf b a) (Finset.mem_univ b))

/-! ### The model -/

section Basic

variable {V : Type*} [DecidableEq V]

/-- Row contributed by vertex `v` when it is measured in basis `b`. -/
def row (A : V → V → ZMod 2) (v : V) : Pauli → V → ZMod 2
  | Z => Pi.single v 1
  | X => A v
  | Y => A v + Pi.single v 1

/-- The row space `R_μ` of a test `μ`. -/
def rowSpace (A : V → V → ZMod 2) (μ : V → Pauli) : Submodule (ZMod 2) (V → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun v => row A v (μ v))

lemma row_mem (A : V → V → ZMod 2) (μ : V → Pauli) (v : V) : row A v (μ v) ∈ rowSpace A μ :=
  Submodule.subset_span ⟨v, rfl⟩

lemma row_mem' (A : V → V → ZMod 2) (μ : V → Pauli) (v : V) (b : Pauli) (h : μ v = b) :
    row A v b ∈ rowSpace A μ := by
  rw [← h]; exact row_mem A μ v

lemma row_ne_zero (A : V → V → ZMod 2) (v : V) (hv : A v ≠ 0) (hvv : A v v = 0) (b : Pauli) :
    row A v b ≠ 0 := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  cases b with
  | X => simpa [row] using hv
  | Z =>
    intro h
    have := congrFun h v
    simp [row, h1] at this
  | Y =>
    intro h
    have := congrFun h v
    simp [row, hvv, h1] at this

variable [Fintype V]

/-- Acceptance probability of the graph-basis state with syndrome `w`. -/
noncomputable def acc (A : V → V → ZMod 2) (p : (V → Pauli) → ℚ) (w : V → ZMod 2) : ℚ :=
  ∑ μ, if w ∈ rowSpace A μ then p μ else 0

/-- Probability that vertex `v` is measured in basis `b`. -/
noncomputable def marg (p : (V → Pauli) → ℚ) (v : V) (b : Pauli) : ℚ :=
  ∑ μ, if μ v = b then p μ else 0

/-- Acceptance of the error `b` on `v` by tests that do not measure `v` in basis `b`. -/
noncomputable def excess (A : V → V → ZMod 2) (p : (V → Pauli) → ℚ) (v : V) (b : Pauli) : ℚ :=
  ∑ μ, if μ v ≠ b ∧ row A v b ∈ rowSpace A μ then p μ else 0

/-- `p` is a probability distribution on tests that only use bases from `S`. -/
structure IsProtocol (S : Finset Pauli) (p : (V → Pauli) → ℚ) : Prop where
  nonneg : ∀ μ, 0 ≤ p μ
  sum_one : ∑ μ, p μ = 1
  supp : ∀ μ, p μ ≠ 0 → ∀ v, μ v ∈ S

/-- `p` attains the conjectured bound `β(p) ≤ 1/|S|`. -/
def Attains (S : Finset Pauli) (A : V → V → ZMod 2) (p : (V → Pauli) → ℚ) : Prop :=
  IsProtocol S p ∧ ∀ w, w ≠ 0 → acc A p w * S.card ≤ 1

lemma acc_zero (A : V → V → ZMod 2) {S : Finset Pauli} {p : (V → Pauli) → ℚ}
    (hp : IsProtocol S p) : acc A p 0 = 1 := by
  simp [acc, hp.sum_one]

lemma marg_le_acc (A : V → V → ZMod 2) (p : (V → Pauli) → ℚ) (hp : ∀ μ, 0 ≤ p μ) (v : V)
    (b : Pauli) : marg p v b ≤ acc A p (row A v b) := by
  unfold marg acc
  refine Finset.sum_le_sum fun μ _ => ?_
  by_cases h : μ v = b
  · rw [ite_eq_left h, ite_eq_left (row_mem' A μ v b h)]
  · rw [ite_eq_right h]
    split_ifs
    · exact hp μ
    · exact le_rfl

lemma sum_marg {S : Finset Pauli} {p : (V → Pauli) → ℚ} (hp : IsProtocol S p) (v : V) :
    ∑ b ∈ S, marg p v b = 1 := by
  unfold marg
  rw [Finset.sum_comm, ← hp.sum_one]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_ite_eq]
  by_cases h0 : p μ = 0
  · simp [h0]
  · simp [hp.supp μ h0 v]

/-- **Saturation lemma.** A protocol attaining the bound measures every non-isolated vertex
in each allowed basis with probability `1/|S|`, and a test measuring `v` in basis `μ v` never
accepts the other two single-qubit error syndromes on `v`. -/
theorem saturation {S : Finset Pauli} {A : V → V → ZMod 2} {p : (V → Pauli) → ℚ}
    (hp : Attains S A p) (v : V) (hv : A v ≠ 0) (hvv : A v v = 0) :
    (∀ b ∈ S, marg p v b * S.card = 1) ∧
      (∀ μ, p μ ≠ 0 → ∀ b ∈ S, b ≠ μ v → row A v b ∉ rowSpace A μ) := by
  obtain ⟨hpr, hbd⟩ := hp
  have hsum := sum_marg hpr v
  have hk : (0 : ℚ) < S.card := by
    have hne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hsum
      exact zero_ne_one hsum
    exact_mod_cast hne.card_pos
  have hacc : ∀ b, acc A p (row A v b) * S.card ≤ 1 :=
    fun b => hbd _ (row_ne_zero A v hv hvv b)
  have hE0 : ∀ b, 0 ≤ excess A p v b := fun b =>
    Finset.sum_nonneg fun μ _ => by
      split_ifs
      · exact hpr.nonneg μ
      · exact le_rfl
  have hsplit : ∀ b, acc A p (row A v b) = marg p v b + excess A p v b := by
    intro b
    simp only [acc, marg, excess, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    by_cases h : μ v = b
    · simp [h, row_mem' A μ v b h]
    · simp [h]
  have hsumE : ∑ b ∈ S, excess A p v b = 0 := by
    have h1 : ∑ b ∈ S, acc A p (row A v b) * S.card ≤ ∑ b ∈ S, (1 : ℚ) :=
      Finset.sum_le_sum fun b _ => hacc b
    rw [← Finset.sum_mul, Finset.sum_congr rfl fun b _ => hsplit b, Finset.sum_add_distrib,
      hsum] at h1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have h3 : 0 ≤ ∑ b ∈ S, excess A p v b := Finset.sum_nonneg fun b _ => hE0 b
    have h4 : 1 + ∑ b ∈ S, excess A p v b ≤ 1 :=
      le_of_mul_le_mul_right (by linarith) hk
    linarith
  refine ⟨fun b hbS => ?_, fun μ hμ b hbS hne hmem => ?_⟩
  · have hle : ∀ b', marg p v b' * S.card ≤ 1 := fun b' =>
      le_trans (mul_le_mul_of_nonneg_right (marg_le_acc A p hpr.nonneg v b') hk.le) (hacc b')
    have hz : ∑ b' ∈ S, (1 - marg p v b' * S.card) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]
      simp
    have := (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => sub_nonneg.mpr (hle b')).mp hz b hbS
    linarith
  · have hEb : excess A p v b = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hE0 b).mp hsumE b hbS
    have hnn : ∀ μ' ∈ (Finset.univ : Finset (V → Pauli)),
        0 ≤ (if μ' v ≠ b ∧ row A v b ∈ rowSpace A μ' then p μ' else 0) := fun μ' _ => by
      split_ifs
      · exact hpr.nonneg μ'
      · exact le_rfl
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hEb μ (Finset.mem_univ μ)
    rw [ite_eq_left ⟨fun h => hne h.symm, hmem⟩] at hterm
    exact hμ hterm

end Basic

/-! ### One side of the join: the marker is `none` -/

section Side

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The vector `(w + c·n, a)` on `Option U`, where `n = A none ∘ some` is the marker's
neighbourhood and `a` is the marker coordinate. -/
def sv (A : Option U → Option U → ZMod 2) (w : U → ZMod 2) (c a : ZMod 2) : Option U → ZMod 2
  | none => a
  | some x => w x + c * A none (some x)

/-- The representative of the coset `{sv c a}` that a test with marker basis `b` sees. -/
def svB (A : Option U → Option U → ZMod 2) (w : U → ZMod 2) : Pauli → ZMod 2 → Option U → ZMod 2
  | X, a => sv A w 0 a
  | Z, a => sv A w a 0
  | Y, a => sv A w a 0

/-- Span of the non-marker rows. -/
def B (A : Option U → Option U → ZMod 2) (μ : Option U → Pauli) :
    Submodule (ZMod 2) (Option U → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun x : U => row A (some x) (μ (some x)))

omit [Fintype U] in
lemma B_le (A : Option U → Option U → ZMod 2) (μ : Option U → Pauli) : B A μ ≤ rowSpace A μ :=
  Submodule.span_mono (by rintro _ ⟨x, rfl⟩; exact ⟨some x, rfl⟩)

omit [Fintype U] in
lemma sv_add_rowX (A : Option U → Option U → ZMod 2) (hA : A none none = 0) (w : U → ZMod 2)
    (c a : ZMod 2) : sv A w c a + row A none X = sv A w (c + 1) a := by
  funext o
  cases o with
  | none => simp only [sv, row, Pi.add_apply, hA, add_zero]
  | some x => simp only [sv, row, Pi.add_apply]; ring

omit [Fintype U] in
lemma sv_add_rowZ (A : Option U → Option U → ZMod 2) (w : U → ZMod 2) (c a : ZMod 2) :
    sv A w c a + row A none Z = sv A w c (a + 1) := by
  funext o
  cases o with
  | none => simp [sv, row]
  | some x => simp [sv, row]

omit [Fintype U] in
lemma sv_add_rowY (A : Option U → Option U → ZMod 2) (hA : A none none = 0) (w : U → ZMod 2)
    (c a : ZMod 2) : sv A w c a + row A none Y = sv A w (c + 1) (a + 1) := by
  funext o
  cases o with
  | none => simp [sv, row, hA]
  | some x => simp only [sv, row, Pi.add_apply, ne_eq, reduceCtorEq, not_false_eq_true,
      Pi.single_eq_of_ne, add_zero]; ring

omit [Fintype U] in
lemma memX (A : Option U → Option U → ZMod 2) (hA : A none none = 0) (μ : Option U → Pauli)
    (hμ : μ none = X) (w : U → ZMod 2) (c a : ZMod 2) :
    sv A w c a ∈ rowSpace A μ ↔ sv A w 0 a ∈ rowSpace A μ := by
  have hr : row A none X ∈ rowSpace A μ := row_mem' A μ none X hμ
  rcases zmod2_cases c with rfl | rfl
  · exact Iff.rfl
  · have h := sv_add_rowX A hA w 0 a
    rw [zero_add] at h
    rw [← h, Submodule.add_mem_iff_left _ hr]

omit [Fintype U] in
lemma memZ (A : Option U → Option U → ZMod 2) (μ : Option U → Pauli)
    (hμ : μ none = Z) (w : U → ZMod 2) (c a : ZMod 2) :
    sv A w c a ∈ rowSpace A μ ↔ sv A w c 0 ∈ rowSpace A μ := by
  have hr : row A none Z ∈ rowSpace A μ := row_mem' A μ none Z hμ
  rcases zmod2_cases a with rfl | rfl
  · exact Iff.rfl
  · have h := sv_add_rowZ A w c 0
    rw [zero_add] at h
    rw [← h, Submodule.add_mem_iff_left _ hr]

omit [Fintype U] in
lemma memY (A : Option U → Option U → ZMod 2) (hA : A none none = 0) (μ : Option U → Pauli)
    (hμ : μ none = Y) (w : U → ZMod 2) (c a : ZMod 2) :
    sv A w c a ∈ rowSpace A μ ↔ sv A w (c + a) 0 ∈ rowSpace A μ := by
  have hr : row A none Y ∈ rowSpace A μ := row_mem' A μ none Y hμ
  rcases zmod2_cases a with rfl | rfl
  · rw [add_zero]
  · have h := sv_add_rowY A hA w (c + 1) 0
    rw [zero_add, add_assoc, zmod2_one_add_one, add_zero] at h
    rw [← h, Submodule.add_mem_iff_left _ hr]

/-- Probability that the marker is measured in basis `b` and the test accepts `svB b a`. -/
noncomputable def q (A : Option U → Option U → ZMod 2) (p : (Option U → Pauli) → ℚ)
    (w : U → ZMod 2) (b : Pauli) (a : ZMod 2) : ℚ :=
  ∑ μ, if μ none = b ∧ svB A w b a ∈ rowSpace A μ then p μ else 0

lemma q_nonneg (A : Option U → Option U → ZMod 2) (p : (Option U → Pauli) → ℚ)
    (hp : ∀ μ, 0 ≤ p μ) (w : U → ZMod 2) (b : Pauli) (a : ZMod 2) : 0 ≤ q A p w b a :=
  Finset.sum_nonneg fun μ _ => by
    split_ifs
    · exact hp μ
    · exact le_rfl

/-- Constraint (T): the acceptance of `(w + c·n, a)` splits by the marker basis. -/
lemma acc_sv (A : Option U → Option U → ZMod 2) (hA : A none none = 0)
    (p : (Option U → Pauli) → ℚ) (w : U → ZMod 2) (c a : ZMod 2) :
    acc A p (sv A w c a) = q A p w X a + q A p w Z c + q A p w Y (c + a) := by
  simp only [acc, q, svB, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  cases h : μ none with
  | X => simp [memX A hA μ h w c a]
  | Z => simp [memZ A μ h w c a]
  | Y => simp [memY A hA μ h w c a]

/-- Constraint (B): a test cannot accept both representatives `svB b 0` and `svB b 1`. -/
lemma block_le (S : Finset Pauli) (hXS : X ∈ S) (hZS : Z ∈ S)
    (A : Option U → Option U → ZMod 2) (hA : A none none = 0) (hN : A none ≠ 0)
    (p : (Option U → Pauli) → ℚ) (hp : Attains S A p) (w : U → ZMod 2) (b : Pauli) :
    (q A p w b 0 + q A p w b 1) * S.card ≤ 1 := by
  obtain ⟨-, hsat⟩ := saturation hp none hN hA
  have hk0 : (0 : ℚ) ≤ S.card := Nat.cast_nonneg _
  have hm : marg p none b * S.card ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (marg_le_acc A p hp.1.nonneg none b) hk0)
      (hp.2 _ (row_ne_zero A none hN hA b))
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hk0) hm
  obtain ⟨r, hrS, hrb, hdiff⟩ :
      ∃ r ∈ S, r ≠ b ∧ svB A w b 0 + row A none r = svB A w b 1 := by
    cases b with
    | X => exact ⟨Z, hZS, by decide, by simpa [svB] using sv_add_rowZ A w 0 0⟩
    | Z => exact ⟨X, hXS, by decide, by simpa [svB] using sv_add_rowX A hA w 0 0⟩
    | Y => exact ⟨X, hXS, by decide, by simpa [svB] using sv_add_rowX A hA w 0 0⟩
  unfold q marg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  have hp0 := hp.1.nonneg μ
  by_cases hb : μ none = b
  · by_cases h0 : p μ = 0
    · simp [h0]
    · by_cases hf : svB A w b 0 ∈ rowSpace A μ
      · have hg : svB A w b 1 ∉ rowSpace A μ := by
          intro hg
          apply hsat μ h0 r hrS (by rw [hb]; exact hrb)
          have := sub_mem hg hf
          rwa [← hdiff, add_sub_cancel_left] at this
        simp [hb, hf, hg]
      · by_cases hg : svB A w b 1 ∈ rowSpace A μ <;> simp [hb, hf, hg, hp0]
  · simp [hb]

lemma q_Y_eq_zero (S : Finset Pauli) (A : Option U → Option U → ZMod 2)
    (p : (Option U → Pauli) → ℚ) (hp : IsProtocol S p) (hY : Y ∉ S) (w : U → ZMod 2)
    (a : ZMod 2) : q A p w Y a = 0 := by
  unfold q
  refine Finset.sum_eq_zero fun μ _ => ?_
  split_ifs with h
  · by_contra h0
    exact hY (h.1 ▸ hp.supp μ h0 none)
  · rfl

/-- Everything the final inequality needs about one side, scaled by `k = |S|`. -/
lemma side_facts (S : Finset Pauli) (hXS : X ∈ S) (hZS : Z ∈ S)
    (A : Option U → Option U → ZMod 2) (hA : A none none = 0) (hN : A none ≠ 0)
    (p : (Option U → Pauli) → ℚ) (hp : Attains S A p) (w : U → ZMod 2) :
    (∀ b a, 0 ≤ (S.card : ℚ) * q A p w b a) ∧
    (∀ b, (S.card : ℚ) * q A p w b 0 + (S.card : ℚ) * q A p w b 1 ≤ 1) ∧
    (∀ c a, sv A w c a ≠ 0 →
      (S.card : ℚ) * q A p w X a + (S.card : ℚ) * q A p w Z c +
        (S.card : ℚ) * q A p w Y (c + a) ≤ 1) ∧
    (∀ c a, sv A w c a = 0 →
      (S.card : ℚ) * q A p w X a + (S.card : ℚ) * q A p w Z c +
        (S.card : ℚ) * q A p w Y (c + a) = S.card) ∧
    (Y ∉ S → ∀ a, (S.card : ℚ) * q A p w Y a = 0) := by
  have hk0 : (0 : ℚ) ≤ S.card := Nat.cast_nonneg _
  refine ⟨fun b a => mul_nonneg hk0 (q_nonneg A p hp.1.nonneg w b a), fun b => ?_,
    fun c a hne => ?_, fun c a he => ?_, fun hY a => ?_⟩
  · have := block_le S hXS hZS A hA hN p hp w b
    linarith
  · have h := hp.2 _ hne
    rw [acc_sv A hA p w c a] at h
    linarith
  · have h := acc_sv A hA p w c a
    rw [he, acc_zero A hp.1] at h
    linear_combination (S.card : ℚ) * h.symm
  · rw [q_Y_eq_zero S A p hp.1 hY w a, mul_zero]

end Side

/-! ### The 1-join -/

section Join

variable {U₁ U₂ : Type*} [Fintype U₁] [DecidableEq U₁] [Fintype U₂] [DecidableEq U₂]

/-- The 1-join: delete both markers and join every neighbour of `m₁` to every neighbour of `m₂`. -/
def joinAdj (A₁ : Option U₁ → Option U₁ → ZMod 2) (A₂ : Option U₂ → Option U₂ → ZMod 2) :
    U₁ ⊕ U₂ → U₁ ⊕ U₂ → ZMod 2
  | .inl x, .inl x' => A₁ (some x) (some x')
  | .inr y, .inr y' => A₂ (some y) (some y')
  | .inl x, .inr y => A₁ (some x) none * A₂ none (some y)
  | .inr y, .inl x => A₂ (some y) none * A₁ none (some x)

/-- The glued test: `μ₁` on `U₁`, `μ₂` on `U₂`, markers forgotten. -/
def glue (μ₁ : Option U₁ → Pauli) (μ₂ : Option U₂ → Pauli) : U₁ ⊕ U₂ → Pauli :=
  Sum.elim (fun x => μ₁ (some x)) (fun y => μ₂ (some y))

/-- The glued protocol: sample both sides independently, keep pairs whose marker bases are
partners, rescale by `k = |S|`, forget the markers. -/
noncomputable def joinProt (k : ℚ) (p₁ : (Option U₁ → Pauli) → ℚ)
    (p₂ : (Option U₂ → Pauli) → ℚ) (μ : U₁ ⊕ U₂ → Pauli) : ℚ :=
  ∑ μ₁, ∑ μ₂, if μ₂ none = bar (μ₁ none) ∧ glue μ₁ μ₂ = μ then k * (p₁ μ₁ * p₂ μ₂) else 0

def lft (w : U₁ ⊕ U₂ → ZMod 2) : U₁ → ZMod 2 := fun x => w (Sum.inl x)

def rgt (w : U₁ ⊕ U₂ → ZMod 2) : U₂ → ZMod 2 := fun y => w (Sum.inr y)

/-- `(u, a) ↦ (u, a·n₂)`. -/
def phi1 (A₂ : Option U₂ → Option U₂ → ZMod 2) :
    (Option U₁ → ZMod 2) →ₗ[ZMod 2] (U₁ ⊕ U₂ → ZMod 2) where
  toFun f := Sum.elim (fun x => f (some x)) (fun y => f none * A₂ none (some y))
  map_add' f g := by funext j; cases j <;> simp [add_mul]
  map_smul' c f := by funext j; cases j <;> simp [mul_assoc]

/-- `(u, a) ↦ (a·n₁, u)`. -/
def phi2 (A₁ : Option U₁ → Option U₁ → ZMod 2) :
    (Option U₂ → ZMod 2) →ₗ[ZMod 2] (U₁ ⊕ U₂ → ZMod 2) where
  toFun f := Sum.elim (fun x => f none * A₁ none (some x)) (fun y => f (some y))
  map_add' f g := by funext j; cases j <;> simp [add_mul]
  map_smul' c f := by funext j; cases j <;> simp [mul_assoc]

omit [Fintype U₁] [Fintype U₂] in
lemma row_inl (A₁ : Option U₁ → Option U₁ → ZMod 2) (A₂ : Option U₂ → Option U₂ → ZMod 2)
    (x : U₁) (b : Pauli) : row (joinAdj A₁ A₂) (Sum.inl x) b = phi1 A₂ (row A₁ (some x) b) := by
  funext j
  cases b <;> cases j <;> simp [row, joinAdj, phi1, Pi.single_apply]

omit [Fintype U₁] [Fintype U₂] in
lemma row_inr (A₁ : Option U₁ → Option U₁ → ZMod 2) (A₂ : Option U₂ → Option U₂ → ZMod 2)
    (y : U₂) (b : Pauli) : row (joinAdj A₁ A₂) (Sum.inr y) b = phi2 A₁ (row A₂ (some y) b) := by
  funext j
  cases b <;> cases j <;> simp [row, joinAdj, phi2, Pi.single_apply]

omit [Fintype U₁] [Fintype U₂] in
/-- **Row spaces of glued tests** (row space of a 1-join). -/
lemma rowSpace_join (A₁ : Option U₁ → Option U₁ → ZMod 2) (A₂ : Option U₂ → Option U₂ → ZMod 2)
    (μ₁ : Option U₁ → Pauli) (μ₂ : Option U₂ → Pauli) :
    rowSpace (joinAdj A₁ A₂) (glue μ₁ μ₂) = (B A₁ μ₁).map (phi1 A₂) ⊔ (B A₂ μ₂).map (phi2 A₁) := by
  simp only [rowSpace, B, Submodule.map_span, ← Submodule.span_union]
  congr 1
  ext f
  simp only [Set.mem_range, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨j, rfl⟩
    rcases j with x | y
    · exact Or.inl ⟨_, ⟨x, rfl⟩, (row_inl A₁ A₂ x _).symm⟩
    · exact Or.inr ⟨_, ⟨y, rfl⟩, (row_inr A₁ A₂ y _).symm⟩
  · rintro (⟨_, ⟨x, rfl⟩, rfl⟩ | ⟨_, ⟨y, rfl⟩, rfl⟩)
    · exact ⟨Sum.inl x, row_inl A₁ A₂ x _⟩
    · exact ⟨Sum.inr y, row_inr A₁ A₂ y _⟩

omit [Fintype U₁] [Fintype U₂] in
lemma mem_join (A₁ : Option U₁ → Option U₁ → ZMod 2) (A₂ : Option U₂ → Option U₂ → ZMod 2)
    (μ₁ : Option U₁ → Pauli) (μ₂ : Option U₂ → Pauli) (w : U₁ ⊕ U₂ → ZMod 2)
    (hw : w ∈ rowSpace (joinAdj A₁ A₂) (glue μ₁ μ₂)) :
    ∃ α β : ZMod 2, sv A₁ (lft w) β α ∈ B A₁ μ₁ ∧ sv A₂ (rgt w) α β ∈ B A₂ μ₂ := by
  rw [rowSpace_join, Submodule.mem_sup] at hw
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hw
  obtain ⟨b₁, hb₁, rfl⟩ := Submodule.mem_map.mp hy₁
  obtain ⟨b₂, hb₂, rfl⟩ := Submodule.mem_map.mp hy₂
  refine ⟨b₁ none, b₂ none, ?_, ?_⟩
  · convert hb₁ using 1
    funext o
    cases o with
    | none => rfl
    | some x => simp [sv, lft, phi1, phi2, zmod2_aux']
  · convert hb₂ using 1
    funext o
    cases o with
    | none => rfl
    | some y => simp [sv, rgt, phi1, phi2, zmod2_aux]

omit [Fintype U₁] [Fintype U₂] in
/-- Every glued test that accepts `w` is counted by one term `q₁(b, a) · q₂(b̄, a)`. -/
lemma accept_witness (A₁ : Option U₁ → Option U₁ → ZMod 2) (A₂ : Option U₂ → Option U₂ → ZMod 2)
    (hA₁ : A₁ none none = 0) (hA₂ : A₂ none none = 0)
    (μ₁ : Option U₁ → Pauli) (μ₂ : Option U₂ → Pauli) (hc : μ₂ none = bar (μ₁ none))
    (w : U₁ ⊕ U₂ → ZMod 2) (hw : w ∈ rowSpace (joinAdj A₁ A₂) (glue μ₁ μ₂)) :
    ∃ a, svB A₁ (lft w) (μ₁ none) a ∈ rowSpace A₁ μ₁ ∧
      svB A₂ (rgt w) (μ₂ none) a ∈ rowSpace A₂ μ₂ := by
  obtain ⟨α, β, h₁, h₂⟩ := mem_join A₁ A₂ μ₁ μ₂ w hw
  have h₁' := B_le A₁ μ₁ h₁
  have h₂' := B_le A₂ μ₂ h₂
  rw [hc]
  cases hb : μ₁ none with
  | X =>
    exact ⟨α, (memX A₁ hA₁ μ₁ hb _ β α).mp h₁',
      (memZ A₂ μ₂ (by simp [hc, hb, bar]) _ α β).mp h₂'⟩
  | Z =>
    exact ⟨β, (memZ A₁ μ₁ hb _ β α).mp h₁',
      (memX A₂ hA₂ μ₂ (by simp [hc, hb, bar]) _ α β).mp h₂'⟩
  | Y =>
    refine ⟨β + α, (memY A₁ hA₁ μ₁ hb _ β α).mp h₁', ?_⟩
    have := (memY A₂ hA₂ μ₂ (by simp [hc, hb, bar]) _ α β).mp h₂'
    show sv A₂ (rgt w) (β + α) 0 ∈ rowSpace A₂ μ₂
    rw [add_comm]
    exact this

lemma acc_joinProt (k : ℚ) (A₁ : Option U₁ → Option U₁ → ZMod 2)
    (A₂ : Option U₂ → Option U₂ → ZMod 2) (p₁ : (Option U₁ → Pauli) → ℚ)
    (p₂ : (Option U₂ → Pauli) → ℚ) (w : U₁ ⊕ U₂ → ZMod 2) :
    acc (joinAdj A₁ A₂) (joinProt k p₁ p₂) w =
      ∑ μ₁, ∑ μ₂, if μ₂ none = bar (μ₁ none) ∧ w ∈ rowSpace (joinAdj A₁ A₂) (glue μ₁ μ₂)
        then k * (p₁ μ₁ * p₂ μ₂) else 0 := by
  unfold acc joinProt
  calc _ = ∑ μ, ∑ μ₁, ∑ μ₂, (if μ₂ none = bar (μ₁ none) ∧ glue μ₁ μ₂ = μ ∧
        w ∈ rowSpace (joinAdj A₁ A₂) μ then k * (p₁ μ₁ * p₂ μ₂) else 0) := by
        refine Finset.sum_congr rfl fun μ _ => ?_
        split_ifs with h
        · refine Finset.sum_congr rfl fun μ₁ _ => Finset.sum_congr rfl fun μ₂ _ => ?_
          simp only [h, and_true]
        · symm
          exact Finset.sum_eq_zero fun μ₁ _ => Finset.sum_eq_zero fun μ₂ _ => by simp [h]
    _ = ∑ μ₁, ∑ μ₂, ∑ μ, (if μ₂ none = bar (μ₁ none) ∧ glue μ₁ μ₂ = μ ∧
        w ∈ rowSpace (joinAdj A₁ A₂) μ then k * (p₁ μ₁ * p₂ μ₂) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ₁ _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun μ₁ _ => Finset.sum_congr rfl fun μ₂ _ => ?_
        rw [Finset.sum_eq_single (glue μ₁ μ₂)]
        · simp
        · intro μ _ hμ
          simp [Ne.symm hμ]
        · simp

lemma sum_joinProt (k : ℚ) (p₁ : (Option U₁ → Pauli) → ℚ) (p₂ : (Option U₂ → Pauli) → ℚ) :
    ∑ μ, joinProt k p₁ p₂ μ = ∑ μ₁, k * p₁ μ₁ * marg p₂ none (bar (μ₁ none)) := by
  unfold joinProt marg
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ₁ _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ₂ _ => ?_
  rw [Finset.sum_eq_single (glue μ₁ μ₂)]
  · by_cases hc : μ₂ none = bar (μ₁ none) <;> simp [hc, mul_assoc]
  · intro μ _ hμ
    simp [Ne.symm hμ]
  · simp

/-- **Relaxation:** `acc_p(w) ≤ F / k`. -/
lemma acc_join_le (A₁ : Option U₁ → Option U₁ → ZMod 2) (A₂ : Option U₂ → Option U₂ → ZMod 2)
    (hA₁ : A₁ none none = 0) (hA₂ : A₂ none none = 0)
    (p₁ : (Option U₁ → Pauli) → ℚ) (p₂ : (Option U₂ → Pauli) → ℚ)
    (hp₁ : ∀ μ, 0 ≤ p₁ μ) (hp₂ : ∀ μ, 0 ≤ p₂ μ) (k : ℚ) (hk : 0 ≤ k) (w : U₁ ⊕ U₂ → ZMod 2) :
    acc (joinAdj A₁ A₂) (joinProt k p₁ p₂) w ≤
      k * ∑ b, ∑ a, q A₁ p₁ (lft w) b a * q A₂ p₂ (rgt w) (bar b) a := by
  rw [acc_joinProt]
  have key : ∀ μ₁ μ₂, (if μ₂ none = bar (μ₁ none) ∧ w ∈ rowSpace (joinAdj A₁ A₂) (glue μ₁ μ₂)
      then k * (p₁ μ₁ * p₂ μ₂) else 0) ≤
      k * ∑ b, ∑ a, (if μ₁ none = b ∧ svB A₁ (lft w) b a ∈ rowSpace A₁ μ₁ then p₁ μ₁ else 0) *
        (if μ₂ none = bar b ∧ svB A₂ (rgt w) (bar b) a ∈ rowSpace A₂ μ₂ then p₂ μ₂ else 0) := by
    intro μ₁ μ₂
    have hnn : ∀ b a,
        0 ≤ (if μ₁ none = b ∧ svB A₁ (lft w) b a ∈ rowSpace A₁ μ₁ then p₁ μ₁ else 0) *
          (if μ₂ none = bar b ∧ svB A₂ (rgt w) (bar b) a ∈ rowSpace A₂ μ₂ then p₂ μ₂ else 0) := by
      intro b a
      apply mul_nonneg
      · split_ifs
        · exact hp₁ μ₁
        · exact le_rfl
      · split_ifs
        · exact hp₂ μ₂
        · exact le_rfl
    split_ifs with hC
    · obtain ⟨hc, hw⟩ := hC
      obtain ⟨a, m₁, m₂⟩ := accept_witness A₁ A₂ hA₁ hA₂ μ₁ μ₂ hc w hw
      refine mul_le_mul_of_nonneg_left ?_ hk
      have hterm :
          (if μ₁ none = μ₁ none ∧ svB A₁ (lft w) (μ₁ none) a ∈ rowSpace A₁ μ₁ then p₁ μ₁ else 0) *
          (if μ₂ none = bar (μ₁ none) ∧ svB A₂ (rgt w) (bar (μ₁ none)) a ∈ rowSpace A₂ μ₂
            then p₂ μ₂ else 0) = p₁ μ₁ * p₂ μ₂ := by
        rw [ite_eq_left ⟨rfl, m₁⟩, ite_eq_left ⟨hc, by rw [← hc]; exact m₂⟩]
      exact le_trans (le_of_eq hterm.symm) (le_sum_sum hnn (μ₁ none) a)
    · exact mul_nonneg hk (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun a _ => hnn b a)
  calc _ ≤ ∑ μ₁, ∑ μ₂, k * ∑ b, ∑ a,
          (if μ₁ none = b ∧ svB A₁ (lft w) b a ∈ rowSpace A₁ μ₁ then p₁ μ₁ else 0) *
          (if μ₂ none = bar b ∧ svB A₂ (rgt w) (bar b) a ∈ rowSpace A₂ μ₂ then p₂ μ₂ else 0) :=
        Finset.sum_le_sum fun μ₁ _ => Finset.sum_le_sum fun μ₂ _ => key μ₁ μ₂
    _ = _ := by
        simp only [q, Finset.sum_mul, Finset.mul_sum]
        exact sum_perm4' (α := Option U₁ → Pauli) (β := Option U₂ → Pauli) (γ := Pauli)
          (δ := ZMod 2) _

end Join

/-! ### The inequality on `K₄` and the degenerate cases: pure arithmetic -/

set_option linter.unusedVariables false in
/-- **Inequality on `K₄`** (bilinear inequality for two fractional matchings). Lower-case variables: side 1 with (T) and (B);
upper-case: side 2 with (T) only. Certificates were found by linear programming. -/
lemma k4 (x0 x1 z0 z1 y0 y1 X0 X1 Z0 Z1 Y0 Y1 : ℚ)
    (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1)
    (hX0 : 0 ≤ X0) (hX1 : 0 ≤ X1) (hZ0 : 0 ≤ Z0) (hZ1 : 0 ≤ Z1) (hY0 : 0 ≤ Y0) (hY1 : 0 ≤ Y1)
    (t00 : x0 + z0 + y0 ≤ 1) (t10 : x0 + z1 + y1 ≤ 1) (t01 : x1 + z0 + y1 ≤ 1)
    (t11 : x1 + z1 + y0 ≤ 1)
    (bx : x0 + x1 ≤ 1) (bz : z0 + z1 ≤ 1) (bY : y0 + y1 ≤ 1)
    (T00 : X0 + Z0 + Y0 ≤ 1) (T10 : X0 + Z1 + Y1 ≤ 1) (T01 : X1 + Z0 + Y1 ≤ 1)
    (T11 : X1 + Z1 + Y0 ≤ 1) :
    x0 * Z0 + x1 * Z1 + z0 * X0 + z1 * X1 + y0 * Y0 + y1 * Y1 ≤ 1 := by
  have g10 : 0 ≤ 1 - x0 - z1 - y1 := by linarith
  have g01 : 0 ≤ 1 - x1 - z0 - y1 := by linarith
  have gbx : 0 ≤ 1 - x0 - x1 := by linarith
  have gbz : 0 ≤ 1 - z0 - z1 := by linarith
  have gby : 0 ≤ 1 - y0 - y1 := by linarith
  have G00 : 0 ≤ 1 - X0 - Z0 - Y0 := by linarith
  have G10 : 0 ≤ 1 - X0 - Z1 - Y1 := by linarith
  have G01 : 0 ≤ 1 - X1 - Z0 - Y1 := by linarith
  have G11 : 0 ≤ 1 - X1 - Z1 - Y0 := by linarith
  rcases le_total Z0 Z1 with hZ | hZ <;> rcases le_total X0 X1 with hX | hX <;>
    rcases le_total Y0 Y1 with hY | hY
  all_goals
    have hZ' := sub_nonneg.mpr hZ
    have hX' := sub_nonneg.mpr hX
    have hY' := sub_nonneg.mpr hY
    linarith [mul_nonneg hx0 G00, mul_nonneg hz1 G11, mul_nonneg hy1 G10, mul_nonneg g10 G11,
      mul_nonneg g10 hX', mul_nonneg gbx hZ1, mul_nonneg gbz hX0, mul_nonneg gby hY0,
      mul_nonneg hx0 hZ', mul_nonneg hz0 hX', mul_nonneg hy1 hY', mul_nonneg gbz hX1,
      mul_nonneg hz1 hX', mul_nonneg hy0 hY', mul_nonneg gby hY1, mul_nonneg hx1 G11,
      mul_nonneg hz0 G00, mul_nonneg hy1 G01, mul_nonneg g01 G00, mul_nonneg g01 hX',
      mul_nonneg gbx hZ0, mul_nonneg hx1 hZ', mul_nonneg g10 G00, mul_nonneg g10 hZ']

set_option linter.unusedVariables false in
/-- Side 1 degenerate with `w₁ = 0` (corner `(c, a) = (0, 0)`). -/
lemma degen0 (k x0 x1 z0 z1 y0 y1 X0 X1 Z0 Z1 Y0 Y1 : ℚ)
    (hk : (k = 2 ∧ y0 = 0 ∧ y1 = 0) ∨ k = 3)
    (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1)
    (hX0 : 0 ≤ X0) (hX1 : 0 ≤ X1) (hZ0 : 0 ≤ Z0) (hZ1 : 0 ≤ Z1) (hY0 : 0 ≤ Y0) (hY1 : 0 ≤ Y1)
    (bx : x0 + x1 ≤ 1) (bz : z0 + z1 ≤ 1) (bY : y0 + y1 ≤ 1)
    (hd : x0 + z0 + y0 = k) (T : X0 + Z0 + Y0 ≤ 1) :
    x0 * Z0 + x1 * Z1 + z0 * X0 + z1 * X1 + y0 * Y0 + y1 * Y1 ≤ 1 := by
  rcases hk with ⟨rfl, rfl, rfl⟩ | rfl
  · have e1 : x0 = 1 := by linarith
    have e2 : z0 = 1 := by linarith
    have e3 : x1 = 0 := by linarith
    have e4 : z1 = 0 := by linarith
    subst e1 e2 e3 e4
    linarith
  · have e1 : x0 = 1 := by linarith
    have e2 : z0 = 1 := by linarith
    have e5 : y0 = 1 := by linarith
    have e3 : x1 = 0 := by linarith
    have e4 : z1 = 0 := by linarith
    have e6 : y1 = 0 := by linarith
    subst e1 e2 e3 e4 e5 e6
    linarith

set_option linter.unusedVariables false in
/-- Side 1 degenerate with `w₁ = n₁` (corner `(c, a) = (1, 0)`). -/
lemma degen1 (k x0 x1 z0 z1 y0 y1 X0 X1 Z0 Z1 Y0 Y1 : ℚ)
    (hk : (k = 2 ∧ y0 = 0 ∧ y1 = 0) ∨ k = 3)
    (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1)
    (hX0 : 0 ≤ X0) (hX1 : 0 ≤ X1) (hZ0 : 0 ≤ Z0) (hZ1 : 0 ≤ Z1) (hY0 : 0 ≤ Y0) (hY1 : 0 ≤ Y1)
    (bx : x0 + x1 ≤ 1) (bz : z0 + z1 ≤ 1) (bY : y0 + y1 ≤ 1)
    (hd : x0 + z1 + y1 = k) (T : X1 + Z0 + Y1 ≤ 1) :
    x0 * Z0 + x1 * Z1 + z0 * X0 + z1 * X1 + y0 * Y0 + y1 * Y1 ≤ 1 := by
  rcases hk with ⟨rfl, rfl, rfl⟩ | rfl
  · have e1 : x0 = 1 := by linarith
    have e2 : z1 = 1 := by linarith
    have e3 : x1 = 0 := by linarith
    have e4 : z0 = 0 := by linarith
    subst e1 e2 e3 e4
    linarith
  · have e1 : x0 = 1 := by linarith
    have e2 : z1 = 1 := by linarith
    have e5 : y1 = 1 := by linarith
    have e3 : x1 = 0 := by linarith
    have e4 : z0 = 0 := by linarith
    have e6 : y0 = 0 := by linarith
    subst e1 e2 e3 e4 e5 e6
    linarith

/-! ### Main theorem -/

section Main

variable {U₁ U₂ : Type*} [Fintype U₁] [DecidableEq U₁] [Fintype U₂] [DecidableEq U₂]

/-- **Theorem 1 (1-join closure).** Let `S = {X, Z}` (DHZ Conjecture 3) or `S = {X, Y, Z}`
(DHZ Conjecture 2). If `A₁` and `A₂` have non-isolated, loop-free markers `none` and both attain
`β ≤ 1/|S|`, then the 1-join `joinAdj A₁ A₂` attains it as well, via `joinProt`. -/
theorem join_attains (S : Finset Pauli) (hS : S = {X, Z} ∨ S = Finset.univ)
    (A₁ : Option U₁ → Option U₁ → ZMod 2) (A₂ : Option U₂ → Option U₂ → ZMod 2)
    (hA₁ : A₁ none none = 0) (hA₂ : A₂ none none = 0) (hN₁ : A₁ none ≠ 0) (hN₂ : A₂ none ≠ 0)
    (p₁ : (Option U₁ → Pauli) → ℚ) (p₂ : (Option U₂ → Pauli) → ℚ)
    (h₁ : Attains S A₁ p₁) (h₂ : Attains S A₂ p₂) :
    Attains S (joinAdj A₁ A₂) (joinProt (S.card : ℚ) p₁ p₂) := by
  have hXS : X ∈ S := by rcases hS with rfl | rfl <;> decide
  have hZS : Z ∈ S := by rcases hS with rfl | rfl <;> decide
  have hbar : ∀ b ∈ S, bar b ∈ S := by rcases hS with rfl | rfl <;> decide
  have hk : ((S.card : ℚ) = 2 ∧ Y ∉ S) ∨ (S.card : ℚ) = 3 := by
    rcases hS with rfl | rfl
    · left
      refine ⟨?_, by decide⟩
      have : ({X, Z} : Finset Pauli).card = 2 := by decide
      rw [this]; norm_num
    · right
      have : (Finset.univ : Finset Pauli).card = 3 := by decide
      rw [this]; norm_num
  have hk0 : (0 : ℚ) ≤ S.card := Nat.cast_nonneg _
  obtain ⟨hsat₂, -⟩ := saturation h₂ none hN₂ hA₂
  refine ⟨⟨fun μ => ?_, ?_, fun μ hμ v => ?_⟩, fun w hw => ?_⟩
  · -- nonnegativity
    unfold joinProt
    refine Finset.sum_nonneg fun μ₁ _ => Finset.sum_nonneg fun μ₂ _ => ?_
    split_ifs
    · exact mul_nonneg hk0 (mul_nonneg (h₁.1.nonneg μ₁) (h₂.1.nonneg μ₂))
    · exact le_rfl
  · -- normalisation
    rw [sum_joinProt, ← h₁.1.sum_one]
    refine Finset.sum_congr rfl fun μ₁ _ => ?_
    by_cases h0 : p₁ μ₁ = 0
    · simp [h0]
    · have hm : marg p₂ none (bar (μ₁ none)) * S.card = 1 :=
        hsat₂ _ (hbar _ (h₁.1.supp μ₁ h0 none))
      calc (S.card : ℚ) * p₁ μ₁ * marg p₂ none (bar (μ₁ none))
          = p₁ μ₁ * (marg p₂ none (bar (μ₁ none)) * S.card) := by ring
        _ = p₁ μ₁ := by rw [hm, mul_one]
  · -- only bases from `S`
    by_contra hv
    apply hμ
    unfold joinProt
    refine Finset.sum_eq_zero fun μ₁ _ => Finset.sum_eq_zero fun μ₂ _ => ?_
    split_ifs with hc
    · obtain ⟨-, rfl⟩ := hc
      rcases v with x | y
      · have : p₁ μ₁ = 0 := by
          by_contra h0
          exact hv (h₁.1.supp μ₁ h0 (some x))
        simp [this]
      · have : p₂ μ₂ = 0 := by
          by_contra h0
          exact hv (h₂.1.supp μ₂ h0 (some y))
        simp [this]
    · rfl
  · -- the bound
    have hb := acc_join_le A₁ A₂ hA₁ hA₂ p₁ p₂ h₁.1.nonneg h₂.1.nonneg _ hk0 w
    rw [sum_pauli] at hb
    simp only [sum_zmod2, bar] at hb
    obtain ⟨n1, b1, t1, d1, y1⟩ := side_facts S hXS hZS A₁ hA₁ hN₁ p₁ h₁ (lft w)
    obtain ⟨n2, b2, t2, d2, y2⟩ := side_facts S hXS hZS A₂ hA₂ hN₂ p₂ h₂ (rgt w)
    have nzA : ∀ c, sv A₁ (lft w) c 1 ≠ 0 := fun c h => by
      have := congrFun h none
      simp [sv] at this
    have nzB : ∀ c, sv A₂ (rgt w) c 1 ≠ 0 := fun c h => by
      have := congrFun h none
      simp [sv] at this
    have hkA : ((S.card : ℚ) = 2 ∧ (S.card : ℚ) * q A₁ p₁ (lft w) Y 0 = 0 ∧
        (S.card : ℚ) * q A₁ p₁ (lft w) Y 1 = 0) ∨ (S.card : ℚ) = 3 := by
      rcases hk with ⟨h2, hY⟩ | h3
      · exact Or.inl ⟨h2, y1 hY 0, y1 hY 1⟩
      · exact Or.inr h3
    have hkB : ((S.card : ℚ) = 2 ∧ (S.card : ℚ) * q A₂ p₂ (rgt w) Y 0 = 0 ∧
        (S.card : ℚ) * q A₂ p₂ (rgt w) Y 1 = 0) ∨ (S.card : ℚ) = 3 := by
      rcases hk with ⟨h2, hY⟩ | h3
      · exact Or.inl ⟨h2, y2 hY 0, y2 hY 1⟩
      · exact Or.inr h3
    have hF : (S.card * q A₁ p₁ (lft w) X 0) * (S.card * q A₂ p₂ (rgt w) Z 0)
        + (S.card * q A₁ p₁ (lft w) X 1) * (S.card * q A₂ p₂ (rgt w) Z 1)
        + (S.card * q A₁ p₁ (lft w) Z 0) * (S.card * q A₂ p₂ (rgt w) X 0)
        + (S.card * q A₁ p₁ (lft w) Z 1) * (S.card * q A₂ p₂ (rgt w) X 1)
        + (S.card * q A₁ p₁ (lft w) Y 0) * (S.card * q A₂ p₂ (rgt w) Y 0)
        + (S.card * q A₁ p₁ (lft w) Y 1) * (S.card * q A₂ p₂ (rgt w) Y 1) ≤ (1 : ℚ) := by
      by_cases e10 : sv A₁ (lft w) 0 0 = 0
      · -- Case B, w₁ = 0
        have hw2 : sv A₂ (rgt w) 0 0 ≠ 0 := by
          intro e20
          apply hw
          funext j
          rcases j with x | y
          · simpa [sv, lft] using congrFun e10 (some x)
          · simpa [sv, rgt] using congrFun e20 (some y)
        have hd := d1 0 0 e10
        have hT := t2 0 0 hw2
        simp only [add_zero] at hd hT
        exact degen0 _ _ _ _ _ _ _ _ _ _ _ _ _ hkA (n1 X 0) (n1 X 1) (n1 Z 0) (n1 Z 1)
          (n1 Y 0) (n1 Y 1) (n2 X 0) (n2 X 1) (n2 Z 0) (n2 Z 1) (n2 Y 0) (n2 Y 1)
          (b1 X) (b1 Z) (b1 Y) hd hT
      · by_cases e11 : sv A₁ (lft w) 1 0 = 0
        · -- Case B, w₁ = n₁
          have hd := d1 1 0 e11
          have hT := t2 0 1 (nzB 0)
          simp only [add_zero, zero_add] at hd hT
          exact degen1 _ _ _ _ _ _ _ _ _ _ _ _ _ hkA (n1 X 0) (n1 X 1) (n1 Z 0) (n1 Z 1)
            (n1 Y 0) (n1 Y 1) (n2 X 0) (n2 X 1) (n2 Z 0) (n2 Z 1) (n2 Y 0) (n2 Y 1)
            (b1 X) (b1 Z) (b1 Y) hd hT
        · by_cases f10 : sv A₂ (rgt w) 0 0 = 0
          · -- Case C, w₂ = 0: symmetric to Case B
            have hd := d2 0 0 f10
            have hT := t1 0 0 e10
            simp only [add_zero] at hd hT
            have := degen0 _ _ _ _ _ _ _ _ _ _ _ _ _ hkB (n2 X 0) (n2 X 1) (n2 Z 0) (n2 Z 1)
              (n2 Y 0) (n2 Y 1) (n1 X 0) (n1 X 1) (n1 Z 0) (n1 Z 1) (n1 Y 0) (n1 Y 1)
              (b2 X) (b2 Z) (b2 Y) hd hT
            linarith
          · by_cases f11 : sv A₂ (rgt w) 1 0 = 0
            · -- Case C, w₂ = n₂
              have hd := d2 1 0 f11
              have hT := t1 0 1 (nzA 0)
              simp only [add_zero, zero_add] at hd hT
              have := degen1 _ _ _ _ _ _ _ _ _ _ _ _ _ hkB (n2 X 0) (n2 X 1) (n2 Z 0) (n2 Z 1)
                (n2 Y 0) (n2 Y 1) (n1 X 0) (n1 X 1) (n1 Z 0) (n1 Z 1) (n1 Y 0) (n1 Y 1)
                (b2 X) (b2 Z) (b2 Y) hd hT
              linarith
            · -- Case A (generic): inequality on K₄
              have s00 := t1 0 0 e10
              have s10 := t1 1 0 e11
              have s01 := t1 0 1 (nzA 0)
              have s11 := t1 1 1 (nzA 1)
              have S00 := t2 0 0 f10
              have S10 := t2 1 0 f11
              have S01 := t2 0 1 (nzB 0)
              have S11 := t2 1 1 (nzB 1)
              simp only [add_zero, zero_add, zmod2_one_add_one] at s00 s10 s01 s11 S00 S10 S01 S11
              exact k4 _ _ _ _ _ _ _ _ _ _ _ _ (n1 X 0) (n1 X 1) (n1 Z 0) (n1 Z 1) (n1 Y 0)
                (n1 Y 1) (n2 X 0) (n2 X 1) (n2 Z 0) (n2 Z 1) (n2 Y 0) (n2 Y 1)
                s00 s10 s01 s11 (b1 X) (b1 Z) (b1 Y) S00 S10 S01 S11
    have hb' := mul_le_mul_of_nonneg_right hb hk0
    linarith [hb', hF]

end Main

end GSV

#print axioms GSV.join_attains
