/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.InfiniteRelaxation.Minimality
public import ReasLib.Analysis.Real.IntervalAffine
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.Linarith

/-!
# The scalar pure integer infinite relaxation

Finitely supported nonnegative integer assignments on `ℝ` are feasible
when their weighted sum plus the shift is integral. Via the identification
of `ℝ` with one-dimensional vectors, the module expresses validity,
minimality, extremality, and the symmetry equation in scalar form.

Minimal valid coefficients are period-one, vanish at zero, and take
value one at the negative shift modulo integers. A valid midpoint
decomposition of a minimal coefficient has minimal components that
inherit its additivity pairs.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.3.1.
-/

@[expose] public section

open scoped IntegerVectorNotation

private abbrev realAsR1 : ℝ ≃ (Fin 1 → ℝ) := (Equiv.funUnique (Fin 1) ℝ).symm

private abbrev scalarIntAssignmentEquiv : (ℝ →₀ ℤ) ≃ ((Fin 1 → ℝ) →₀ ℤ) :=
  Finsupp.equivCongrLeft realAsR1

private theorem scalarIntAssignmentEquiv_sum_apply_zero (x : ℝ →₀ ℤ) :
    (scalarIntAssignmentEquiv x).sum (fun r n ↦ (n : ℝ) * r 0) =
      x.sum (fun r n ↦ (n : ℝ) * r) := by
  rw [scalarIntAssignmentEquiv, Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_eq_mapDomain]
  rw [Finsupp.sum_mapDomain_index]
  · simp [realAsR1, Equiv.funUnique_symm_apply, uniqueElim_const]
  · intro r
    simp
  · intro r m₁ m₂
    rw [Int.cast_add, add_mul]

private theorem pureIntegerBalance_scalarIntAssignmentEquiv_apply_zero
    (f : ℝ) (x : ℝ →₀ ℤ) :
    pure_integer_balance (fun _ : Fin 1 ↦ f) (scalarIntAssignmentEquiv x) 0 =
      f + x.sum (fun r n ↦ (n : ℝ) * r) := by
  rw [pure_integer_balance_apply, scalarIntAssignmentEquiv_sum_apply_zero]

/-- The one-dimensional pure integer infinite relaxation `G_f`, consisting of finitely supported
integer families with nonnegative coefficients whose weighted sum plus `f` is integral. It is
the pullback of the vector feasible set in dimension one. -/
abbrev pure_integer_feasible_set_on_R (f : ℝ) : Set (ℝ →₀ ℤ) :=
  (Finsupp.equivCongrLeft (Equiv.funUnique (Fin 1) ℝ).symm) ⁻¹'
    pure_integer_feasible_set (fun _ : Fin 1 ↦ f)

/-- Membership in `pure_integer_feasible_set_on_R f` is exactly the nonnegativity and
integrality condition from the one-dimensional pure integer infinite relaxation. -/
theorem mem_pure_integer_feasible_set_on_R_iff {f : ℝ} {x : ℝ →₀ ℤ} :
    x ∈ pure_integer_feasible_set_on_R f ↔
      (∀ r, 0 ≤ x r) ∧
        f + x.sum (fun r n ↦ (n : ℝ) * r) ∈ Set.range fun z : ℤ ↦ (z : ℝ) := by
  change scalarIntAssignmentEquiv x ∈ pure_integer_feasible_set (fun _ : Fin 1 ↦ f) ↔ _
  rw [mem_pure_integer_feasible_set_iff]
  constructor
  · rintro ⟨h_nonneg, h_lattice⟩
    refine ⟨?_, ?_⟩
    · intro r
      simpa [scalarIntAssignmentEquiv, realAsR1, Equiv.funUnique_apply,
        Equiv.funUnique_symm_apply, uniqueElim_const] using h_nonneg (realAsR1 r)
    · have hzero := mem_integerVectors_iff_forall.mp h_lattice 0
      rwa [pureIntegerBalance_scalarIntAssignmentEquiv_apply_zero] at hzero
  · rintro ⟨h_nonneg, h_lattice⟩
    refine ⟨?_, mem_integerVectors_iff_forall.mpr ?_⟩
    · intro r
      simpa [scalarIntAssignmentEquiv, realAsR1, Equiv.funUnique_apply,
        Equiv.funUnique_symm_apply, uniqueElim_const] using h_nonneg (r 0)
    · intro i
      rw [Subsingleton.elim i 0, pureIntegerBalance_scalarIntAssignmentEquiv_apply_zero]
      exact h_lattice

/-- A scalar valid function is nonnegative and has weighted sum at least one for every feasible
assignment. Its vector formulation uses evaluation at coordinate zero. -/
abbrev pure_integer_valid_function_on_R (f : ℝ) (π : ℝ → ℝ) : Prop :=
  pure_integer_valid_function (fun _ : Fin 1 ↦ f) (fun r : Fin 1 → ℝ ↦ π (r 0))

/-- A scalar minimal valid function is pointwise minimal among valid functions.
The scalar function is interpreted on one-dimensional vectors by evaluation at coordinate zero. -/
abbrev pure_integer_minimal_valid_function_on_R (f : ℝ) (π : ℝ → ℝ) : Prop :=
  pure_integer_minimal_valid_function (fun _ : Fin 1 ↦ f) (fun r : Fin 1 → ℝ ↦ π (r 0))

/-- A scalar extreme valid function agrees with both components of every valid midpoint decomposition.
The scalar function is interpreted on one-dimensional vectors by evaluation at coordinate zero. -/
abbrev pure_integer_extreme_valid_function_on_R (f : ℝ) (π : ℝ → ℝ) : Prop :=
  pure_integer_extreme_valid_function (fun _ : Fin 1 ↦ f) (fun r : Fin 1 → ℝ ↦ π (r 0))

/-- Scalar validity is the corresponding vector property in dimension one,
with the function pulled back along evaluation at coordinate zero. -/
theorem pure_integer_valid_function_on_R_iff {f : ℝ} {π : ℝ → ℝ} :
    pure_integer_valid_function_on_R f π ↔
      pure_integer_valid_function (fun _ : Fin 1 ↦ f) (fun r : Fin 1 → ℝ ↦ π (r 0)) :=
  Iff.rfl

/-- Scalar minimal validity is the corresponding vector property in dimension one,
with the function pulled back along evaluation at coordinate zero. -/
theorem pure_integer_minimal_valid_function_on_R_iff {f : ℝ} {π : ℝ → ℝ} :
    pure_integer_minimal_valid_function_on_R f π ↔
      pure_integer_minimal_valid_function (fun _ : Fin 1 ↦ f) (fun r : Fin 1 → ℝ ↦ π (r 0)) :=
  Iff.rfl

/-- Scalar extreme validity is the corresponding vector property in dimension one,
with the function pulled back along evaluation at coordinate zero. -/
theorem pure_integer_extreme_valid_function_on_R_iff {f : ℝ} {π : ℝ → ℝ} :
    pure_integer_extreme_valid_function_on_R f π ↔
      pure_integer_extreme_valid_function (fun _ : Fin 1 ↦ f) (fun r : Fin 1 → ℝ ↦ π (r 0)) :=
  Iff.rfl

/-- In dimension one, the vector symmetry condition for the shift `f` is equivalent to the
scalar identity `π r + π (-f - r) = 1` for every real `r`. -/
theorem satisfies_symmetry_condition_real_iff {f : ℝ} {π : ℝ → ℝ} :
    satisfies_symmetry_condition (fun _ : Fin 1 ↦ f) (fun r : Fin 1 → ℝ ↦ π (r 0)) ↔
      ∀ r : ℝ, π r + π (-f - r) = 1 := by
  constructor
  · intro h r
    simpa using h (fun _ ↦ r)
  · intro h r
    simpa using h (r 0)

/-- Minimality on `ℝ` can be used through pointwise domination among valid functions. -/
theorem pure_integer_minimal_valid_function_on_R_eq_of_le
    {f : ℝ} {π π' : ℝ → ℝ} (hπ : pure_integer_minimal_valid_function_on_R f π)
    (hπ' : pure_integer_valid_function_on_R f π') (hle : ∀ r, π' r ≤ π r) :
    π' = π := by
  have hle' : ∀ r : Fin 1 → ℝ, π' (r 0) ≤ π (r 0) := fun r ↦ hle (r 0)
  have hEq :
      (fun r : Fin 1 → ℝ ↦ π' (r 0)) = fun r : Fin 1 → ℝ ↦ π (r 0) :=
    pure_integer_minimal_valid_function_eq_of_le hπ hπ' hle'
  ext r
  exact congrFun hEq (fun _ ↦ r)

/-- A scalar minimal valid function for shift `f` is `1`-periodic, vanishes at `0` and `1`,
takes the value `1` at `1 - f`, and is bounded on bounded intervals. -/
theorem pureIntegerMinimalValidFunctionOnR_periodicEndpoints
    {f : ℝ} {π : ℝ → ℝ}
    (hπ : pure_integer_minimal_valid_function_on_R f π) :
    Function.Periodic π 1 ∧
      π 0 = 0 ∧
        π 1 = 0 ∧
          π (1 - f) = 1 ∧
            BoundedOnBoundedIntervals π := by
  -- First package the scalar `1`-periodicity coming from integer periodicity in the canonical
  -- `Fin 1` owner.
  have hperiodicVec :
      integer_periodic_on_rn (fun r : Fin 1 → ℝ ↦ π (r 0)) :=
    pure_integer_minimal_valid_function_periodic hπ
  have hperiodic : Function.Periodic π 1 := by
    intro r
    simpa using (hperiodicVec (fun _ : Fin 1 ↦ r) (fun _ : Fin 1 ↦ (1 : ℤ))).symm
  have hzero : π 0 = 0 := by
    simpa using pure_integer_minimal_valid_function_zero_eq_zero hπ
  -- Read off the remaining distinguished values from periodicity and the `π (-f) = 1` identity.
  have hone : π 1 = 0 := by
    calc
      π 1 = π 0 := by simpa using hperiodic 0
      _ = 0 := hzero
  have hnegf : π (-f) = 1 := by
    simpa using pure_integer_minimal_valid_function_neg_f_eq_one hπ
  have honeMinusF : π (1 - f) = 1 := by
    calc
      π (1 - f) = π (-f) := by
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hperiodic (-f)
      _ = 1 := hnegf
  have hbounded : BoundedOnBoundedIntervals π := by
    -- The scalar bridge inherits the global `[0, 1]` bound enjoyed by every minimal valid
    -- function, so every bounded interval has a uniform absolute-value bound.
    rw [boundedOnBoundedIntervals_iff]
    intro x y _hxy
    refine ⟨1, ?_⟩
    intro z hz
    have hz_nonneg : 0 ≤ π z := by
      simpa using hπ.nonneg (fun _ : Fin 1 ↦ z)
    have hz_le_one : π z ≤ 1 := by
      simpa using pure_integer_minimal_valid_function_le_one hπ (fun _ : Fin 1 ↦ z)
    exact abs_le.mpr ⟨by linarith, hz_le_one⟩
  exact ⟨hperiodic, hzero, hone, honeMinusF, hbounded⟩

/-- If a scalar minimal valid function is the midpoint of two valid functions for the same shift,
then both components are minimal valid functions. -/
theorem midpointComponentsAreMinimalValidFunctionOnR
    {f : ℝ} {π π₁ π₂ : ℝ → ℝ}
    (hπ : pure_integer_minimal_valid_function_on_R f π)
    (hπ₁ : pure_integer_valid_function_on_R f π₁)
    (hπ₂ : pure_integer_valid_function_on_R f π₂)
    (hmid : π = (1 / 2 : ℝ) • π₁ + (1 / 2 : ℝ) • π₂) :
    pure_integer_minimal_valid_function_on_R f π₁ ∧
      pure_integer_minimal_valid_function_on_R f π₂ := by
  -- Transport the scalar midpoint identity once to the canonical `Fin 1` owner.
  have hmidVec :
      (fun r : Fin 1 → ℝ ↦ π (r 0)) =
        (1 / 2 : ℝ) • (fun r : Fin 1 → ℝ ↦ π₁ (r 0)) +
          (1 / 2 : ℝ) • (fun r : Fin 1 → ℝ ↦ π₂ (r 0)) := by
    ext r
    have hpoint := congrFun hmid (r 0)
    simpa [Pi.add_apply, Pi.smul_apply] using hpoint
  constructor
  · -- The left midpoint component inherits minimality.
    simpa using
      ReasLib.Optimization.IntegerProgramming.GomoryGroup.minimal_left_of_eq_midpoint hπ hπ₁ hπ₂ hmidVec
  · -- The right midpoint component is the symmetric companion case.
    simpa using
      ReasLib.Optimization.IntegerProgramming.GomoryGroup.minimal_right_of_eq_midpoint hπ hπ₁ hπ₂ hmidVec

/-- Every pair where a scalar minimal valid function is additive is also an additivity pair of
both valid components of a midpoint decomposition. -/
theorem scalarMidpointAdditivityTransfer
    {f : ℝ} {π π₁ π₂ : ℝ → ℝ}
    (hπ : pure_integer_minimal_valid_function_on_R f π)
    (hπ₁ : pure_integer_valid_function_on_R f π₁)
    (hπ₂ : pure_integer_valid_function_on_R f π₂)
    (hmid : π = (1 / 2 : ℝ) • π₁ + (1 / 2 : ℝ) • π₂) :
    ∀ ⦃a b : ℝ⦄, π a + π b = π (a + b) →
      π₁ a + π₁ b = π₁ (a + b) ∧
        π₂ a + π₂ b = π₂ (a + b) := by
  -- Rewrite the scalar midpoint decomposition and its additivity points in the `Fin 1` owner.
  have hmidVec :
      (fun r : Fin 1 → ℝ ↦ π (r 0)) =
        (1 / 2 : ℝ) • (fun r : Fin 1 → ℝ ↦ π₁ (r 0)) +
          (1 / 2 : ℝ) • (fun r : Fin 1 → ℝ ↦ π₂ (r 0)) := by
    ext r
    have hpoint := congrFun hmid (r 0)
    simpa [Pi.add_apply, Pi.smul_apply] using hpoint
  have haddSubset :=
    ReasLib.Optimization.IntegerProgramming.GomoryGroup.additivitySet_subset_inter_of_eq_midpoint hπ hπ₁ hπ₂ hmidVec
  intro a b hadd
  have haddMem :
      ((fun _ : Fin 1 ↦ a), (fun _ : Fin 1 ↦ b)) ∈
        ReasLib.Optimization.IntegerProgramming.GomoryGroup.additivitySet (fun r : Fin 1 → ℝ ↦ π (r 0)) := by
    exact ReasLib.Optimization.IntegerProgramming.GomoryGroup.mem_additivitySet_iff.mpr (by simpa using hadd)
  have hcomponents := haddSubset haddMem
  rw [Set.mem_inter_iff] at hcomponents
  constructor
  · -- The first component inherits the same scalar additivity identity.
    simpa using ReasLib.Optimization.IntegerProgramming.GomoryGroup.mem_additivitySet_iff.mp hcomponents.1
  · -- The second component inherits the same scalar additivity identity.
    simpa using ReasLib.Optimization.IntegerProgramming.GomoryGroup.mem_additivitySet_iff.mp hcomponents.2
