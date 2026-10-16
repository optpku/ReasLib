import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Lemma_8_45
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b472df89d83dbd821e94967d







-- Declarations for this item will be appended below by the statement pipeline.

universe u

open scoped BigOperators

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {m : ℕ}

local notation "Λ" => EuclideanSpace ℝ (Fin m)

/-  The nonnegative multiplier function `λ : Fin m → ℝ≥0` viewed as the corresponding Euclidean
multiplier vector in `ℝ^m`. -/

def recovered_0 (lam : Fin m → NNReal) : Λ :=
  WithLp.toLp 2 (fun i ↦ (lam i : ℝ))

-- Proof sketch: unfold `dual_projected_subgradient_multiplier_vector`; the `i`-th coordinate is
-- definitionally the real coercion of the `i`-th nonnegative multiplier coordinate.
/-  Evaluating `dual_projected_subgradient_multiplier_vector lam` at `i` returns the real value of
the `i`-th multiplier coordinate. -/

example : @recovered_0 = @_root_.dual_projected_subgradient_multiplier_vector := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (lam : Fin m → NNReal) (i : Fin m) :
    dual_projected_subgradient_multiplier_vector lam i = (lam i : ℝ) := by
  first
  | exact _root_.dual_projected_subgradient_multiplier_vector_apply
  | exact _root_.dual_projected_subgradient_multiplier_vector_apply (lam := lam) (i := i)
  | solve | apply _root_.dual_projected_subgradient_multiplier_vector_apply <;> assumption

#print axioms recovered_1
section

variable {X XStar : Set E} {f : E → ℝ} {g : Fin m → E → ℝ} {fOpt L ρ : ℝ}
variable (xSel : (Fin m → NNReal) → {x // x ∈ X}) (γ : ℕ → ℝ) (lam0 : Fin m → NNReal)

local notation "lamSeq" =>
  dual_projected_subgradient_method X g xSel γ lam0

local notation "xSeq" =>
  dual_projected_subgradient_primal_iterate X g xSel γ lam0

local notation "constraintSeq" =>
  fun n ↦ dual_projected_subgradient_constraint_vector g (xSeq n : E)

local notation "lamVecSeq" =>
  fun n ↦ dual_projected_subgradient_multiplier_vector (lamSeq n)

local notation "gVec" => fun x i ↦ g i x

/-  The full-history averaged primal iterate from Lemma 8.45. When every constraint vector in the
window `0, …, k` is nonzero, it uses the textbook normalized weights `γ_n / ‖g(x^n)‖₂`. If the
window contains a zero-constraint iterate, the repaired owner falls back to the current iterate
`x^k` rather than silently deleting those indices via Lean's totalized division. -/

def recovered_2 (k : ℕ) : E :=
  if ∃ n : Fin (k + 1), constraintSeq n = 0 then
    (xSeq k : E)
  else
    let denom := ∑ j : Fin (k + 1), γ j / ‖constraintSeq j‖
    ∑ n : Fin (k + 1), ((γ n / ‖constraintSeq n‖) / denom) • (xSeq n : E)

/-  If the full-history window contains a zero-constraint iterate, the repaired average uses the
current iterate `x^k`. -/

example : @recovered_2 = @_root_.dual_projected_subgradient_full_average_iterate := rfl
#print axioms recovered_2

theorem recovered_3
    {k : ℕ}
    (hzero : ∃ n : Fin (k + 1), constraintSeq n = 0) :
    dual_projected_subgradient_full_average_iterate (xSel := xSel) (γ := γ) (lam0 := lam0)
        (X := X) (g := g) k =
      (xSeq k : E) := by
  first
  | exact _root_.dual_projected_subgradient_full_average_iterate_zero_constraint
  | exact _root_.dual_projected_subgradient_full_average_iterate_zero_constraint (k := k) (hzero := hzero)
  | solve | apply _root_.dual_projected_subgradient_full_average_iterate_zero_constraint <;> assumption

#print axioms recovered_3

theorem recovered_4
    {k : ℕ}
    (hactive : ∀ n : Fin (k + 1), constraintSeq n ≠ 0) :
    dual_projected_subgradient_full_average_iterate (xSel := xSel) (γ := γ) (lam0 := lam0)
        (X := X) (g := g) k =
      ∑ n : Fin (k + 1),
        ((γ n / ‖constraintSeq n‖) /
          ∑ j : Fin (k + 1), γ j / ‖constraintSeq j‖) • (xSeq n : E) := by
  first
  | exact _root_.dual_projected_subgradient_full_average_iterate_eq_weighted_sum
  | exact _root_.dual_projected_subgradient_full_average_iterate_eq_weighted_sum (k := k) (hactive := hactive)
  | solve | apply _root_.dual_projected_subgradient_full_average_iterate_eq_weighted_sum <;> assumption

#print axioms recovered_4

def recovered_5 (k : ℕ) : E :=
  if ∃ n ∈ Finset.Icc (k / 2) k, constraintSeq n = 0 then
    (xSeq k : E)
  else
    let denom := Finset.sum (Finset.Icc (k / 2) k) fun j ↦ γ j / ‖constraintSeq j‖
    Finset.sum (Finset.Icc (k / 2) k) fun n ↦
      ((γ n / ‖constraintSeq n‖) / denom) • (xSeq n : E)

/-  If the suffix window contains a zero-constraint iterate, the repaired average uses the
current iterate `x^k`. -/

example : @recovered_5 = @_root_.dual_projected_subgradient_partial_average_iterate := rfl
#print axioms recovered_5

theorem recovered_6
    {k : ℕ}
    (hzero : ∃ n ∈ Finset.Icc (k / 2) k, constraintSeq n = 0) :
    dual_projected_subgradient_partial_average_iterate (xSel := xSel) (γ := γ) (lam0 := lam0)
        (X := X) (g := g) k =
      (xSeq k : E) := by
  first
  | exact _root_.dual_projected_subgradient_partial_average_iterate_zero_constraint
  | exact _root_.dual_projected_subgradient_partial_average_iterate_zero_constraint (k := k) (hzero := hzero)
  | solve | apply _root_.dual_projected_subgradient_partial_average_iterate_zero_constraint <;> assumption

#print axioms recovered_6

theorem recovered_7
    {k : ℕ}
    (hactive : ∀ n ∈ Finset.Icc (k / 2) k, constraintSeq n ≠ 0) :
    dual_projected_subgradient_partial_average_iterate (xSel := xSel) (γ := γ) (lam0 := lam0)
        (X := X) (g := g) k =
      Finset.sum (Finset.Icc (k / 2) k) fun n ↦
        ((γ n / ‖constraintSeq n‖) /
          Finset.sum (Finset.Icc (k / 2) k) fun j ↦ γ j / ‖constraintSeq j‖) • (xSeq n : E) := by
  first
  | exact _root_.dual_projected_subgradient_partial_average_iterate_eq_weighted_sum
  | exact _root_.dual_projected_subgradient_partial_average_iterate_eq_weighted_sum (k := k) (hactive := hactive)
  | solve | apply _root_.dual_projected_subgradient_partial_average_iterate_eq_weighted_sum <;> assumption

#print axioms recovered_7
local notation "fullAvg" =>
  dual_projected_subgradient_full_average_iterate (X := X) (g := g) xSel γ lam0

local notation "partialAvg" =>
  dual_projected_subgradient_partial_average_iterate (X := X) (g := g) xSel γ lam0

/-  Helper for Lemma 8.45: projecting a real number to `ℝ≥0` cannot increase its squared
distance to a nonnegative target. -/

lemma recovered_8 {a b : ℝ} (hb : 0 ≤ b) :
    ((Real.toNNReal a : ℝ) - b) ^ (2 : ℕ) ≤ (a - b) ^ (2 : ℕ) := by
  first
  | exact _root_.toNNReal_sub_sq_le_sub_sq
  | exact _root_.toNNReal_sub_sq_le_sub_sq (a := a) (b := b) (hb := hb)
  | solve | apply _root_.toNNReal_sub_sq_le_sub_sq <;> assumption

#print axioms recovered_8

lemma recovered_9
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt)
    (h_admissible : dual_projected_subgradient_method_is_admissible X f g xSel γ)
    (n : ℕ) :
    f (xSeq n : E) - fOpt ≤ -∑ i, (lamSeq n i : ℝ) * g i (xSeq n : E) := by
  first
  | exact _root_.dualProjectedSubgradientPrimalGapLeNegMultiplierPairing
  | exact _root_.dualProjectedSubgradientPrimalGapLeNegMultiplierPairing (h_problem := h_problem) (h_admissible := h_admissible) (n := n)
  | solve | apply _root_.dualProjectedSubgradientPrimalGapLeNegMultiplierPairing <;> assumption

#print axioms recovered_9
omit [NormedSpace ℝ E] in
/-  Helper for Lemma 8.45: if the normalization denominator over a window `[p, k]` vanishes,
then every constraint vector in that window is zero. -/

lemma recovered_10
    (h_admissible : dual_projected_subgradient_method_is_admissible X f g xSel γ)
    {p k n : ℕ}
    (hzero :
      Finset.sum (Finset.Icc p k) (fun j ↦ γ j / ‖constraintSeq j‖) = 0)
    (hn : n ∈ Finset.Icc p k) :
    constraintSeq n = 0 := by
  first
  | exact _root_.constraintZeroOfWindowDenomEqZero
  | exact _root_.constraintZeroOfWindowDenomEqZero (h_admissible := h_admissible) (p := p) (k := k) (n := n) (hzero := hzero) (hn := hn)
  | solve | apply _root_.constraintZeroOfWindowDenomEqZero <;> assumption

#print axioms recovered_10
omit [NormedSpace ℝ E] in
/-  Helper for Lemma 8.45: if the current constraint vector vanishes, then the positive-part
constraint violation also vanishes. -/

lemma recovered_11
    {x : E}
    (hconstraint : dual_projected_subgradient_constraint_vector g x = 0) :
    positive_constraint_violation gVec x = 0 := by
  first
  | exact _root_.positiveConstraintViolationEqZeroOfConstraintEqZero
  | exact _root_.positiveConstraintViolationEqZeroOfConstraintEqZero (x := x) (hconstraint := hconstraint)
  | solve | apply _root_.positiveConstraintViolationEqZeroOfConstraintEqZero <;> assumption

#print axioms recovered_11
omit [NormedSpace ℝ E] in
/-  Helper for Lemma 8.45: once a zero constraint vector appears, the deterministic update keeps
all later primal iterates fixed, so every later constraint vector also vanishes. -/

lemma recovered_12
    {n k : ℕ} (hnk : n ≤ k) (hconstraint : constraintSeq n = 0) :
    constraintSeq k = 0 := by
  first
  | exact _root_.constraintSeqEqZeroOfLeOfConstraintEqZero
  | exact _root_.constraintSeqEqZeroOfLeOfConstraintEqZero (n := n) (k := k) (hnk := hnk) (hconstraint := hconstraint)
  | solve | apply _root_.constraintSeqEqZeroOfLeOfConstraintEqZero <;> assumption

#print axioms recovered_12
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-  Helper for Lemma 8.45: a test multiplier proportional to the positive part of `g x` has
Euclidean norm at most `ρ` and realizes the penalized constraint term exactly. -/

lemma recovered_13
    {x : E} (hρ : 0 < ρ) :
    ∃ lamBar : Fin m → NNReal,
      ‖dual_projected_subgradient_multiplier_vector lamBar‖ ≤ ρ ∧
        ∑ i, (lamBar i : ℝ) * g i x =
          ρ * positive_constraint_violation gVec x := by
  first
  | exact _root_.positivePartTestMultiplierSpec
  | exact _root_.positivePartTestMultiplierSpec (x := x) (hρ := hρ)
  | solve | apply _root_.positivePartTestMultiplierSpec <;> assumption

#print axioms recovered_13

lemma recovered_14
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt)
    (h_admissible : dual_projected_subgradient_method_is_admissible X f g xSel γ)
    (h_constraint_bound :
      ∀ x ∈ X, ‖dual_projected_subgradient_constraint_vector g x‖ ≤ L)
    {p k : ℕ} (hpk : p ≤ k)
    (hconstraint_zero : constraintSeq k = 0)
    (ρ : ℝ) :
    f (xSeq k : E) - fOpt +
        ρ * positive_constraint_violation gVec (xSeq k : E) ≤
      (L / 2) *
        ((‖lamVecSeq p‖ + ρ) ^ (2 : ℕ) +
            Finset.sum (Finset.Icc p k) fun n ↦ (γ n) ^ (2 : ℕ)) /
          Finset.sum (Finset.Icc p k) γ := by
  first
  | exact _root_.windowPenalizedGapLeOfCurrentConstraintEqZero
  | exact _root_.windowPenalizedGapLeOfCurrentConstraintEqZero (h_problem := h_problem) (h_admissible := h_admissible) (h_constraint_bound := h_constraint_bound) (p := p) (k := k) (hpk := hpk) (hconstraint_zero := hconstraint_zero) (ρ := ρ)
  | solve | apply _root_.windowPenalizedGapLeOfCurrentConstraintEqZero <;> assumption

#print axioms recovered_14

lemma recovered_15
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt)
    (h_admissible : dual_projected_subgradient_method_is_admissible X f g xSel γ)
    (h_constraint_bound :
      ∀ x ∈ X, ‖dual_projected_subgradient_constraint_vector g x‖ ≤ L)
    {p k : ℕ} (hpk : p ≤ k)
    (hzero : Finset.sum (Finset.Icc p k) (fun j ↦ γ j / ‖constraintSeq j‖) = 0)
    (ρ : ℝ) :
    f (xSeq k : E) - fOpt +
        ρ * positive_constraint_violation gVec (xSeq k : E) ≤
      (L / 2) *
        ((‖lamVecSeq p‖ + ρ) ^ (2 : ℕ) +
            Finset.sum (Finset.Icc p k) fun n ↦ (γ n) ^ (2 : ℕ)) /
          Finset.sum (Finset.Icc p k) γ := by
  first
  | exact _root_.windowPenalizedGapLeOfDenomEqZero
  | exact _root_.windowPenalizedGapLeOfDenomEqZero (h_problem := h_problem) (h_admissible := h_admissible) (h_constraint_bound := h_constraint_bound) (p := p) (k := k) (hpk := hpk) (hzero := hzero) (ρ := ρ)
  | solve | apply _root_.windowPenalizedGapLeOfDenomEqZero <;> assumption

#print axioms recovered_15
omit [NormedSpace ℝ E] in
/-  Helper for Lemma 8.45: the one-step squared-distance recursion holds on every active
multiplier update against an arbitrary nonnegative test multiplier. -/

lemma recovered_16
    (n : ℕ) (lamBar : Fin m → NNReal)
    (hconstraint : constraintSeq n ≠ 0) :
    2 * (γ n / ‖constraintSeq n‖) *
        (∑ i, g i (xSeq n : E) * ((lamBar i : ℝ) - (lamSeq n i : ℝ))) ≤
      ‖lamVecSeq n - dual_projected_subgradient_multiplier_vector lamBar‖ ^ (2 : ℕ) +
        (γ n) ^ (2 : ℕ) -
          ‖lamVecSeq (n + 1) - dual_projected_subgradient_multiplier_vector lamBar‖ ^ (2 : ℕ) := by
  first
  | exact _root_.multiplierStepSqDistLe
  | exact _root_.multiplierStepSqDistLe (n := n) (lamBar := lamBar) (hconstraint := hconstraint)
  | solve | apply _root_.multiplierStepSqDistLe <;> assumption

#print axioms recovered_16
omit [NormedSpace ℝ E] in
/-  Helper for Lemma 8.45: the active-window squared-distance estimates telescope to a single
initial multiplier distance plus the accumulated squared stepsizes. -/

lemma recovered_17
    {p k : ℕ} (hpk : p ≤ k) (lamBar : Fin m → NNReal)
    (hactive : ∀ n ∈ Finset.Icc p k, constraintSeq n ≠ 0) :
    2 * (Finset.sum (Finset.Icc p k) fun n ↦
        (γ n / ‖constraintSeq n‖) *
          (∑ i, g i (xSeq n : E) * ((lamBar i : ℝ) - (lamSeq n i : ℝ)))) ≤
      ‖lamVecSeq p - dual_projected_subgradient_multiplier_vector lamBar‖ ^ (2 : ℕ) +
        Finset.sum (Finset.Icc p k) (fun n ↦ (γ n) ^ (2 : ℕ)) := by
  first
  | exact _root_.windowMultiplierPairingLe
  | exact _root_.windowMultiplierPairingLe (p := p) (k := k) (hpk := hpk) (lamBar := lamBar) (hactive := hactive)
  | solve | apply _root_.windowMultiplierPairingLe <;> assumption

#print axioms recovered_17

lemma recovered_18
    {p k : ℕ} :
    let w : ℕ → ℝ := fun n ↦ γ n / ‖constraintSeq n‖
    let xAvg :=
      Finset.sum (Finset.Icc p k) fun n ↦
        (w n / Finset.sum (Finset.Icc p k) w) • (xSeq n : E)
    xAvg = (Finset.Icc p k).centerMass w (fun n ↦ (xSeq n : E)) := by
  first
  | exact _root_.activeWindowAverage_eq_centerMass
  | exact _root_.activeWindowAverage_eq_centerMass (p := p) (k := k)
  | solve | apply _root_.activeWindowAverage_eq_centerMass <;> assumption

#print axioms recovered_18

lemma recovered_19
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt)
    (h_admissible : dual_projected_subgradient_method_is_admissible X f g xSel γ)
    (h_constraint_bound :
      ∀ x ∈ X, ‖dual_projected_subgradient_constraint_vector g x‖ ≤ L)
    {p k : ℕ} (hpk : p ≤ k)
    (hactive : ∀ n ∈ Finset.Icc p k, constraintSeq n ≠ 0)
    (lamBar : Fin m → NNReal) :
    let xAvg :=
      Finset.sum (Finset.Icc p k) fun n ↦
        ((γ n / ‖constraintSeq n‖) /
          Finset.sum (Finset.Icc p k) fun j ↦ γ j / ‖constraintSeq j‖) • (xSeq n : E)
    f xAvg - fOpt +
        ∑ i, (lamBar i : ℝ) * g i xAvg ≤
      (L / 2) *
        (‖lamVecSeq p - dual_projected_subgradient_multiplier_vector lamBar‖ ^ (2 : ℕ) +
            Finset.sum (Finset.Icc p k) fun n ↦ (γ n) ^ (2 : ℕ)) /
          Finset.sum (Finset.Icc p k) γ := by
  first
  | exact _root_.windowGapWithTestMultiplierLeOfActiveWindow
  | exact _root_.windowGapWithTestMultiplierLeOfActiveWindow (h_problem := h_problem) (h_admissible := h_admissible) (h_constraint_bound := h_constraint_bound) (p := p) (k := k) (hpk := hpk) (hactive := hactive) (lamBar := lamBar)
  | solve | apply _root_.windowGapWithTestMultiplierLeOfActiveWindow <;> assumption

#print axioms recovered_19

lemma recovered_20
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt)
    (h_admissible : dual_projected_subgradient_method_is_admissible X f g xSel γ)
    (h_constraint_bound :
      ∀ x ∈ X, ‖dual_projected_subgradient_constraint_vector g x‖ ≤ L)
    {p k : ℕ} (hpk : p ≤ k) (hρ : 0 < ρ)
    (hactive : ∀ n ∈ Finset.Icc p k, constraintSeq n ≠ 0) :
    let xAvg :=
      Finset.sum (Finset.Icc p k) fun n ↦
        ((γ n / ‖constraintSeq n‖) /
          Finset.sum (Finset.Icc p k) fun j ↦ γ j / ‖constraintSeq j‖) • (xSeq n : E)
    f xAvg - fOpt +
        ρ * positive_constraint_violation gVec xAvg ≤
      (L / 2) *
        ((‖lamVecSeq p‖ + ρ) ^ (2 : ℕ) +
            Finset.sum (Finset.Icc p k) fun n ↦ (γ n) ^ (2 : ℕ)) /
          Finset.sum (Finset.Icc p k) γ := by
  first
  | exact _root_.windowPenalizedGapLeOfActiveWindow
  | exact _root_.windowPenalizedGapLeOfActiveWindow (h_problem := h_problem) (h_admissible := h_admissible) (h_constraint_bound := h_constraint_bound) (p := p) (k := k) (hpk := hpk) (hρ := hρ) (hactive := hactive)
  | solve | apply _root_.windowPenalizedGapLeOfActiveWindow <;> assumption

#print axioms recovered_20

lemma recovered_21 {k : ℕ}
    (hactive : ∀ n : Fin (k + 1), constraintSeq n ≠ 0) :
    fullAvg k =
      Finset.sum (Finset.Icc 0 k) fun n ↦
        ((γ n / ‖constraintSeq n‖) /
          Finset.sum (Finset.Icc 0 k) fun j ↦ γ j / ‖constraintSeq j‖) • (xSeq n : E) := by
  first
  | exact _root_.fullWindowIndexBridge
  | exact _root_.fullWindowIndexBridge (k := k) (hactive := hactive)
  | solve | apply _root_.fullWindowIndexBridge <;> assumption

#print axioms recovered_21

theorem recovered_22
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt)
    (h_admissible : dual_projected_subgradient_method_is_admissible X f g xSel γ)
    (h_constraint_bound :
      ∀ x ∈ X, ‖dual_projected_subgradient_constraint_vector g x‖ ≤ L)
    (hρ : 0 < ρ) {k : ℕ} (hk : 2 ≤ k) :
    f (fullAvg k) - fOpt +
        ρ * positive_constraint_violation gVec (fullAvg k) ≤
      (L / 2) *
        ((‖dual_projected_subgradient_multiplier_vector lam0‖ + ρ) ^ (2 : ℕ) +
            Finset.sum (Finset.range (k + 1)) fun n ↦ (γ n) ^ (2 : ℕ)) /
          Finset.sum (Finset.range (k + 1)) γ := by
  first
  | exact _root_.dual_projected_subgradient_full_average_gap_le
  | exact _root_.dual_projected_subgradient_full_average_gap_le (h_problem := h_problem) (h_admissible := h_admissible) (h_constraint_bound := h_constraint_bound) (hρ := hρ) (k := k) (hk := hk)
  | solve | apply _root_.dual_projected_subgradient_full_average_gap_le <;> assumption

#print axioms recovered_22

theorem recovered_23
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt)
    (h_admissible : dual_projected_subgradient_method_is_admissible X f g xSel γ)
    (h_constraint_bound :
      ∀ x ∈ X, ‖dual_projected_subgradient_constraint_vector g x‖ ≤ L)
    (hρ : 0 < ρ) {k : ℕ} (hk : 2 ≤ k) :
    f (partialAvg k) - fOpt +
        ρ * positive_constraint_violation gVec (partialAvg k) ≤
      (L / 2) *
        ((‖lamVecSeq (k / 2)‖ + ρ) ^ (2 : ℕ) +
            Finset.sum (Finset.Icc (k / 2) k) fun n ↦ (γ n) ^ (2 : ℕ)) /
          Finset.sum (Finset.Icc (k / 2) k) γ := by
  first
  | exact _root_.dual_projected_subgradient_partial_average_gap_le
  | exact _root_.dual_projected_subgradient_partial_average_gap_le (h_problem := h_problem) (h_admissible := h_admissible) (h_constraint_bound := h_constraint_bound) (hρ := hρ) (k := k) (hk := hk)
  | solve | apply _root_.dual_projected_subgradient_partial_average_gap_le <;> assumption

#print axioms recovered_23
end

end


end


end Recovery_F_b472df89d83dbd821e94967d
