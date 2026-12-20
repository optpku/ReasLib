/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.ContinuousInfiniteRelaxation
public import ReasLib.Analysis.Convex.Gauge.Interval
import ReasLib.Optimization.IntegerProgramming.ContinuousInfiniteRelaxation.Minimality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The scalar continuous infinite relaxation

A finitely supported nonnegative assignment on the real line is feasible
when its weighted sum plus the shift `f` is an integer. The scalar model
is identified with the vector model in dimension one. For `0 < f < 1`,
the Minkowski gauge of `[-f, 1 - f]` gives the piecewise-linear split
coefficient, which is a minimal valid function.
-/

public section

noncomputable section

open scoped IntegerVectorNotation

namespace ContinuousInfiniteRelaxation.Scalar

-- Export the coordinate computation used by the reducible assignment equivalence
-- while keeping the coordinate equivalence's name private.
set_option backward.privateInPublic true in
/-- A real number corresponds to a constant vector on `Fin 1`, with inverse given by its sole
coordinate. -/
private def realEquivFinOne : ℝ ≃ (Fin 1 → ℝ) where
  toFun r := fun _ ↦ r
  invFun r := r 0
  left_inv := fun _ ↦ rfl
  right_inv r := funext fun i ↦ congrArg r (Subsingleton.elim 0 i)

-- The public reindexing must reduce through the private coordinate equivalence.
set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- Reindex finitely supported nonnegative assignments on the real line by sending each index
to its constant vector on `Fin 1`. -/
abbrev assignmentEquiv : (ℝ →₀ NNReal) ≃ ((Fin 1 → ℝ) →₀ NNReal) :=
  Finsupp.equivCongrLeft realEquivFinOne

private theorem assignmentEquiv_balanceSum
    (y : (ℝ →₀ NNReal)) :
    (assignmentEquiv y).sum (fun r a ↦ (a : ℝ) * r 0) =
      y.sum (fun r a ↦ (a : ℝ) * r) := by
  rw [assignmentEquiv, Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_eq_mapDomain]
  rw [Finsupp.sum_mapDomain_index]
  · simp [realEquivFinOne]
  · intro r
    simp
  · intro r a₁ a₂
    rw [NNReal.coe_add, add_mul]

/-- Reindexing the assignment from the real line to `Fin 1 → ℝ` preserves the weighted cut sum
when the coefficient function is evaluated at the sole coordinate. -/
theorem assignmentEquiv_cutSum
    (ψ : ℝ → ℝ) (y : (ℝ →₀ NNReal)) :
    (assignmentEquiv y).sum (fun r a ↦ ψ (r 0) * (a : ℝ)) =
      y.sum (fun r a ↦ ψ r * (a : ℝ)) := by
  rw [assignmentEquiv, Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_eq_mapDomain]
  rw [Finsupp.sum_mapDomain_index]
  · simp [realEquivFinOne]
  · intro r
    simp
  · intro r a₁ a₂
    rw [NNReal.coe_add, left_distrib]

private theorem balance_assignmentEquiv
    (f : ℝ) (y : (ℝ →₀ NNReal)) :
    continuous_infinite_balance (fun _ : Fin 1 ↦ f) (assignmentEquiv y) 0 =
      f + y.sum (fun r a ↦ (a : ℝ) * r) := by
  rw [continuous_infinite_balance_apply, assignmentEquiv_balanceSum]

/-- The one-dimensional continuous infinite relaxation `R_f` consists of finitely supported
nonnegative coefficient families whose shifted weighted sum is integral. It is the preimage of
the vector feasible set under the assignment equivalence. -/
abbrev feasibleSet (f : ℝ) : Set (ℝ →₀ NNReal) :=
  assignmentEquiv ⁻¹' continuous_infinite_relaxation_feasible_set (fun _ : Fin 1 ↦ f)

/-- A scalar assignment belongs to `R_f` exactly when its weighted sum plus `f` is an integer. -/
theorem mem_feasibleSet_iff
    {f : ℝ} {y : (ℝ →₀ NNReal)} :
    y ∈ feasibleSet f ↔
      ∃ z : ℤ, f + y.sum (fun r a ↦ (a : ℝ) * r) = (z : ℝ) := by
  change assignmentEquiv y ∈ continuous_infinite_relaxation_feasible_set
      (fun _ : Fin 1 ↦ f) ↔ _
  rw [mem_continuous_infinite_relaxation_feasible_set_iff, mem_integerVectors_iff_forall]
  constructor
  · intro hy
    rcases (show ∃ z : ℤ,
      (z : ℝ) =
        continuous_infinite_balance (fun _ : Fin 1 ↦ f) (assignmentEquiv y) 0 from
      hy 0) with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    simpa only [balance_assignmentEquiv] using hz.symm
  · rintro ⟨z, hz⟩ i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    refine ⟨z, ?_⟩
    simpa only [balance_assignmentEquiv] using hz.symm

/-- A function `ψ : ℝ → ℝ` is valid for the scalar continuous infinite relaxation if its cut
inequality holds on every feasible assignment. This is vector validity at `q = 1`, with `ψ`
evaluated at the sole coordinate. -/
abbrev IsValid
    (f : ℝ) (ψ : ℝ → ℝ) : Prop :=
  IsValidFunctionForContinuousInfiniteRelaxation (fun _ : Fin 1 ↦ f) (fun r : Fin 1 → ℝ ↦ ψ (r 0))

/-- Scalar validity for a shift `f` is vector validity at the constant shift on `Fin 1` with
coefficients pulled back along evaluation at zero. -/
theorem isValid_iff
    {f : ℝ} {ψ : ℝ → ℝ} :
    IsValid f ψ ↔
      IsValidFunctionForContinuousInfiniteRelaxation
        (fun _ : Fin 1 ↦ f) (fun r : Fin 1 → ℝ ↦ ψ (r 0)) :=
  Iff.rfl

/-- A one-dimensional valid function satisfies the defining inequality on every feasible point of
`R_f`. -/
theorem IsValid.one_le
    {f : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsValid f ψ)
    {y : (ℝ →₀ NNReal)}
    (hy : y ∈ feasibleSet f) :
    1 ≤ y.sum (fun r a ↦ ψ r * (a : ℝ)) := by
  change assignmentEquiv y ∈ continuous_infinite_relaxation_feasible_set
      (fun _ : Fin 1 ↦ f) at hy
  simpa only [assignmentEquiv_cutSum] using
    continuous_infinite_valid_function_one_le hψ hy

/-- A valid function for the scalar continuous infinite relaxation is minimal if every valid
function pointwise below it is equal to it. This is vector minimal validity at `q = 1`. -/
abbrev IsMinimalValid
    (f : ℝ) (ψ : ℝ → ℝ) : Prop :=
  IsMinimalValidFunctionForContinuousInfiniteRelaxation
    (fun _ : Fin 1 ↦ f) (fun r : Fin 1 → ℝ ↦ ψ (r 0))

/-- Scalar minimal validity for a shift `f` is vector minimal validity at the constant shift on
`Fin 1` with coefficients pulled back along evaluation at zero. -/
theorem isMinimalValid_iff
    {f : ℝ} {ψ : ℝ → ℝ} :
    IsMinimalValid f ψ ↔
      IsMinimalValidFunctionForContinuousInfiniteRelaxation
        (fun _ : Fin 1 ↦ f) (fun r : Fin 1 → ℝ ↦ ψ (r 0)) :=
  Iff.rfl

/-- A valid function pointwise below a minimal valid function for `R_f` equals it. -/
theorem IsMinimalValid.eq_of_le
    {f : ℝ} {ψ ψ' : ℝ → ℝ}
    (hψ : IsMinimalValid f ψ)
    (hψ' : IsValid f ψ')
    (hle : ∀ r : ℝ, ψ' r ≤ ψ r) :
    ψ' = ψ := by
  have hle' : ∀ r : (Fin 1 → ℝ), ψ' (r 0) ≤ ψ (r 0) := fun r ↦ hle (r 0)
  have hEq : (fun r : Fin 1 → ℝ ↦ ψ' (r 0)) = fun r : Fin 1 → ℝ ↦ ψ (r 0) :=
    continuous_infinite_minimal_valid_function_eq_of_le hψ hψ' hle'
  ext r
  exact congrFun hEq (fun _ ↦ r)

/-- A function lying pointwise above a minimal valid function and strictly above it at some point
cannot itself be minimal for the scalar continuous infinite relaxation. -/
theorem IsMinimalValid.not_minimal_of_lt
    {f : ℝ} {ψ₀ ψ : ℝ → ℝ}
    (hψ₀ : IsMinimalValid f ψ₀)
    (hle : ∀ r : ℝ, ψ₀ r ≤ ψ r)
    (hstrict : ∃ r : ℝ, ψ₀ r < ψ r) :
    ¬ IsMinimalValid f ψ := by
  intro hψ
  have hvalid₀ : IsValid f ψ₀ :=
    hψ₀.toIsValidFunctionForContinuousInfiniteRelaxation
  have hEq := IsMinimalValid.eq_of_le hψ hvalid₀ hle
  rcases hstrict with ⟨r, hr⟩
  have hEval : ψ₀ r = ψ r := congrArg (fun φ : ℝ → ℝ ↦ φ r) hEq
  have hnot : ¬ ψ₀ r < ψ r := by
    simp [hEval]
  exact hnot hr

/-- The translate of the closed unit interval by `-f` is `[-f, 1 - f]`. -/
@[expose] def shiftedUnitInterval (f : ℝ) : Set ℝ :=
  Set.Icc (-f) (1 - f)

/-- The translate of `[0, 1]` by `-f` consists of the real numbers `r` satisfying
`0 ≤ r + f ≤ 1`. -/
theorem shiftedUnitInterval_eq
    (f : ℚ) :
    shiftedUnitInterval (f : ℝ) =
      {r : ℝ | 0 ≤ r + (f : ℝ) ∧ r + (f : ℝ) ≤ 1} := by
  ext r
  constructor
  · rintro ⟨hleft, hright⟩
    constructor
    · linarith
    · linarith
  · rintro ⟨hleft, hright⟩
    constructor
    · linarith
    · linarith

/-- The scalar split coefficient is the piecewise-linear function with slopes given by the
reciprocal endpoints of `[-f, 1 - f]`. -/
@[expose] def splitCoefficient (f : ℝ) : ℝ → ℝ :=
  fun r ↦
    if 0 ≤ r then
      r / (1 - f)
    else
      -r / f

/-- The split coefficient at `r` is `r / (1 - f)` for nonnegative `r` and `-r / f` otherwise. -/
@[simp] theorem splitCoefficient_apply
    (f r : ℝ) :
    splitCoefficient f r =
      if 0 ≤ r then
        r / (1 - f)
      else
        -r / f :=
  rfl

/-- For `0 < f < 1`, the scalar split coefficient equals the Minkowski gauge of the translated
unit interval `[-f, 1 - f]`. -/
theorem splitCoefficient_eq_gauge
    {f : ℝ}
    (hf0 : 0 < f)
    (hf1 : f < 1) :
    splitCoefficient f = gauge (shiftedUnitInterval f) := by
  rw [shiftedUnitInterval, gauge_Icc_eq_piecewise (neg_lt_zero.mpr hf0) (sub_pos.mpr hf1)]
  funext r
  simp only [splitCoefficient_apply, div_neg, neg_div]

/-- For a convex real set containing zero in its interior, the gauge of a weighted sum is at
most the corresponding weighted sum of gauges for a finitely supported nonnegative assignment. -/
private lemma gauge_le_assignmentSum
    {K : Set ℝ}
    (hK_convex : Convex ℝ K)
    (hK_zero : (0 : ℝ) ∈ interior K)
    (y : (ℝ →₀ NNReal)) :
    gauge K (y.sum (fun r a ↦ (a : ℝ) * r)) ≤
      y.sum (fun r a ↦ gauge K r * (a : ℝ)) := by
  have hK_absorbent : Absorbent ℝ K :=
    absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hK_zero)
  -- Subadditivity reduces the gauge of the assignment sum to its supported terms.
  calc
    gauge K (y.sum (fun r a ↦ (a : ℝ) * r)) =
        gauge K (y.support.sum (fun r ↦ (y r : ℝ) * r)) := by
          rw [Finsupp.sum]
    _ ≤ y.support.sum (fun r ↦ gauge K ((y r : ℝ) * r)) := by
          simpa using
            gauge_sum_le (s := K) hK_convex hK_absorbent y.support
              (fun r ↦ (y r : ℝ) * r)
    _ = y.support.sum (fun r ↦ gauge K r * (y r : ℝ)) := by
          apply Finset.sum_congr rfl
          intro r hr
          have hyr_nonneg : 0 ≤ (y r : ℝ) := by positivity
          simpa [smul_eq_mul, mul_comm] using
            gauge_smul_of_nonneg (s := K) (a := (y r : ℝ)) hyr_nonneg r
    _ = y.sum (fun r a ↦ gauge K r * (a : ℝ)) := by
          rw [Finsupp.sum]

/-- For `0 < f < 1`, the difference between any integer and `f` has gauge at least one in
`[-f, 1 - f]`. -/
private lemma one_le_gauge_int_sub
    {f : ℝ}
    (hf0 : 0 < f)
    (hf1 : f < 1)
    (z : ℤ) :
    1 ≤ gauge (shiftedUnitInterval f) ((z : ℝ) - f) := by
  have hK_convex : Convex ℝ (shiftedUnitInterval f) := by
    simpa [shiftedUnitInterval] using convex_Icc (-f) (1 - f)
  have hK_zero :
      (0 : ℝ) ∈ interior (shiftedUnitInterval f) := by
    rw [shiftedUnitInterval, interior_Icc]
    exact ⟨neg_lt_zero.mpr hf0, sub_pos.mpr hf1⟩
  have hK_nhds : shiftedUnitInterval f ∈ nhds (0 : ℝ) :=
    mem_interior_iff_mem_nhds.mp hK_zero
  -- Interior membership would force the integer `z` strictly between zero and one.
  apply not_lt.mp
  intro hlt
  have hmem := (gauge_lt_one_iff_mem_interior hK_convex hK_nhds).mp hlt
  rw [shiftedUnitInterval, interior_Icc] at hmem
  have hz0 : (0 : ℝ) < z := by linarith [hmem.1]
  have hz1 : (z : ℝ) < 1 := by linarith [hmem.2]
  have hz0_int : (0 : ℤ) < z := by exact_mod_cast hz0
  have hz1_int : z < (1 : ℤ) := by exact_mod_cast hz1
  omega

/-- For `0 < f < 1`, the scalar split coefficient is valid for `R_f`. -/
private lemma splitCoefficient_valid
    {f : ℝ}
    (hf0 : 0 < f)
    (hf1 : f < 1) :
    IsValid f (splitCoefficient f) := by
  refine ⟨?_⟩
  intro Y hY
  let y : (ℝ →₀ NNReal) := assignmentEquiv.symm Y
  have hY_eq : assignmentEquiv y = Y :=
    assignmentEquiv.apply_symm_apply Y
  have hy : y ∈ feasibleSet f := by
    change assignmentEquiv y ∈
      continuous_infinite_relaxation_feasible_set (fun _ : Fin 1 ↦ f)
    rw [hY_eq]
    exact hY
  obtain ⟨z, hz⟩ :=
    mem_feasibleSet_iff.mp hy
  have hbalance : y.sum (fun r a ↦ (a : ℝ) * r) = (z : ℝ) - f := by
    linarith
  have hK_convex : Convex ℝ (shiftedUnitInterval f) := by
    simpa [shiftedUnitInterval] using convex_Icc (-f) (1 - f)
  have hK_zero :
      (0 : ℝ) ∈ interior (shiftedUnitInterval f) := by
    rw [shiftedUnitInterval, interior_Icc]
    exact ⟨neg_lt_zero.mpr hf0, sub_pos.mpr hf1⟩
  -- Compare the integer-shift gauge with the subadditive gauge sum of the assignment.
  have hscalar :
      1 ≤ y.sum (fun r a ↦ splitCoefficient f r * (a : ℝ)) := by
    calc
      1 ≤ gauge (shiftedUnitInterval f) ((z : ℝ) - f) :=
        one_le_gauge_int_sub hf0 hf1 z
      _ = gauge (shiftedUnitInterval f)
          (y.sum (fun r a ↦ (a : ℝ) * r)) := by rw [hbalance]
      _ ≤ y.sum (fun r a ↦
          gauge (shiftedUnitInterval f) r * (a : ℝ)) :=
        gauge_le_assignmentSum hK_convex hK_zero y
      _ = y.sum (fun r a ↦ splitCoefficient f r * (a : ℝ)) := by
        rw [splitCoefficient_eq_gauge hf0 hf1]
  rw [← hY_eq, assignmentEquiv_cutSum]
  exact hscalar

/-- For `0 < f < 1`, a scalar valid function lying pointwise below the split coefficient
agrees with it everywhere. -/
private lemma eq_splitCoefficient_of_valid_le
    {f : ℝ}
    (hf0 : 0 < f)
    (hf1 : f < 1)
    {ψ' : ℝ → ℝ}
    (hψ' : IsValid f ψ')
    (hle : ∀ r : ℝ, ψ' r ≤ splitCoefficient f r) :
    ψ' = splitCoefficient f := by
  funext r
  apply le_antisymm (hle r)
  rcases lt_trichotomy r 0 with hr_neg | hr_zero | hr_pos
  -- Nonpositive numerator and denominator give a nonnegative quotient on this ray.
  · have ha_nonneg : 0 ≤ -f / r :=
      div_nonneg_of_nonpos (neg_nonpos.mpr hf0.le) hr_neg.le
    let a : NNReal := ⟨-f / r, ha_nonneg⟩
    let y : (ℝ →₀ NNReal) := Finsupp.single r a
    have ha_coe : (a : ℝ) = -f / r := rfl
    have hbalance : f + y.sum (fun s b ↦ (b : ℝ) * s) = (0 : ℤ) := by
      simp [y, ha_coe]
      field_simp [hr_neg.ne]
      ring
    have hy : y ∈ feasibleSet f :=
      mem_feasibleSet_iff.mpr ⟨0, hbalance⟩
    have hcut : 1 ≤ ψ' r * (-f / r) := by
      simpa [y, ha_coe] using IsValid.one_le hψ' hy
    have hscaled : -r ≤ ψ' r * f := by
      calc
        -r = (-r) * 1 := by ring
        _ ≤ (-r) * (ψ' r * (-f / r)) :=
          mul_le_mul_of_nonneg_left hcut (neg_nonneg.mpr hr_neg.le)
        _ = ψ' r * f := by
          field_simp [hr_neg.ne]
    -- The singleton aimed at the left endpoint forces the negative-ray slope.
    simpa [splitCoefficient_apply, not_le.mpr hr_neg] using
      (div_le_iff₀ hf0).mpr hscaled
  · subst r
    have hnonneg : 0 ≤ ψ' 0 := by
      simpa using
        continuousInfiniteValidFunctionNonnegOnRationalVectors
          hψ' (0 : Fin 1 → ℚ)
    simpa [splitCoefficient_apply] using hnonneg
  · have hone_sub_f_pos : 0 < 1 - f := sub_pos.mpr hf1
    have ha_nonneg : 0 ≤ (1 - f) / r :=
      div_nonneg hone_sub_f_pos.le hr_pos.le
    let a : NNReal := ⟨(1 - f) / r, ha_nonneg⟩
    let y : (ℝ →₀ NNReal) := Finsupp.single r a
    have ha_coe : (a : ℝ) = (1 - f) / r := rfl
    have hbalance : f + y.sum (fun s b ↦ (b : ℝ) * s) = (1 : ℤ) := by
      simp [y, ha_coe]
      field_simp [hr_pos.ne']
      ring
    have hy : y ∈ feasibleSet f :=
      mem_feasibleSet_iff.mpr ⟨1, hbalance⟩
    have hcut : 1 ≤ ψ' r * ((1 - f) / r) := by
      simpa [y, ha_coe] using IsValid.one_le hψ' hy
    have hscaled : r ≤ ψ' r * (1 - f) := by
      calc
        r = r * 1 := by ring
        _ ≤ r * (ψ' r * ((1 - f) / r)) :=
          mul_le_mul_of_nonneg_left hcut hr_pos.le
        _ = ψ' r * (1 - f) := by
          field_simp [hr_pos.ne']
    -- The singleton aimed at the right endpoint forces the positive-ray slope.
    simpa [splitCoefficient_apply, hr_pos.le] using
      (div_le_iff₀ hone_sub_f_pos).mpr hscaled

/-- For `0 < f < 1`, a valid function on `Fin 1 → ℝ` below the split coefficient pulled back
along evaluation at zero equals that pullback. -/
private lemma eq_splitCoefficient_of_valid_le_finOne
    {f : ℝ}
    (hf0 : 0 < f)
    (hf1 : f < 1)
    {ψ' : (Fin 1 → ℝ) → ℝ}
    (hψ' : IsValidFunctionForContinuousInfiniteRelaxation (fun _ : Fin 1 ↦ f) ψ')
    (hle : ∀ r : (Fin 1 → ℝ), ψ' r ≤ splitCoefficient f (r 0)) :
    ψ' = fun r : Fin 1 → ℝ ↦ splitCoefficient f (r 0) := by
  let φ : ℝ → ℝ := fun t ↦ ψ' (realEquivFinOne t)
  have hψ'_eq : (fun r : Fin 1 → ℝ ↦ φ (r 0)) = ψ' := by
    funext r
    apply congrArg ψ'
    funext i
    fin_cases i
    rfl
  have hφ_valid : IsValid f φ := by
    change IsValidFunctionForContinuousInfiniteRelaxation
      (fun _ : Fin 1 ↦ f) (fun r : Fin 1 → ℝ ↦ φ (r 0))
    rw [hψ'_eq]
    exact hψ'
  have hφ_le : ∀ t : ℝ, φ t ≤ splitCoefficient f t := by
    intro t
    exact hle (realEquivFinOne t)
  have hφ_eq : φ = splitCoefficient f :=
    eq_splitCoefficient_of_valid_le hf0 hf1 hφ_valid hφ_le
  -- Evaluation at the sole coordinate transports scalar equality back to `ℝ¹`.
  calc
    ψ' = fun r : Fin 1 → ℝ ↦ φ (r 0) := hψ'_eq.symm
    _ = fun r : Fin 1 → ℝ ↦ splitCoefficient f (r 0) :=
      congrArg (fun θ : ℝ → ℝ ↦ fun r : Fin 1 → ℝ ↦ θ (r 0)) hφ_eq

/-- For `0 < f < 1`, the split coefficient is a minimal valid function for the scalar
continuous infinite relaxation `R_f`. -/
theorem splitCoefficient_minimal
    {f : ℝ}
    (hf0 : 0 < f)
    (hf1 : f < 1) :
    IsMinimalValid f (splitCoefficient f) := by
  -- Validity comes from the gauge estimate; minimality is forced by the two endpoint tests.
  exact
    { toIsValidFunctionForContinuousInfiniteRelaxation :=
        splitCoefficient_valid hf0 hf1
      eq_of_le := eq_splitCoefficient_of_valid_le_finOne hf0 hf1 }

/-- The scalar split coefficient is minimal valid when `0 < f` and `f < 1` are available as
`Fact` instances. -/
instance instIsMinimalValidSplitCoefficient
    {f : ℝ} [Fact (0 < f)] [Fact (f < 1)] :
    IsMinimalValid f (splitCoefficient f) :=
  splitCoefficient_minimal
    ‹Fact (0 < f)›.out ‹Fact (f < 1)›.out

end ContinuousInfiniteRelaxation.Scalar
