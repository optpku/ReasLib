/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.NetworkFlow.Ohmic
public import ReasLib.Probability.RandomWalk.Conductance
public import ReasLib.Probability.Kernel.DirichletUniqueness
public import ReasLib.Probability.Kernel.Matrix.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Electrical potentials and harmonicity

On a finite conductance network, zero net current at each interior vertex implies
that its potential is the one-step average under the conductance-weighted random walk.
Thus an electrical potential is harmonic outside the boundary.

If the walk is irreducible with respect to counting measure, the potential is uniquely
determined by its values on a nonempty boundary.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory

noncomputable section

namespace ProbabilityTheory

universe u

variable {E : Type u}

section

variable [Fintype E]

/-- Zero net Ohm-law current at a state gives the weighted one-step averaging identity. -/
private lemma electricalPotential_average_eq
    {p C : E → E → ℝ≥0∞} [hWalk : IsRandomWalkWithWeights p C]
    {A : Set E} {u : E → ℝ} (hu : IsFlowOutside A (electricalCurrent C u)) {x : E} (hx : x ∉ A) :
    u x = ∑ y : E, (p x y).toReal * u y := by
  have hnet_zero : netFlowAt (electricalCurrent C u) x = 0 := hu.netFlowAt_eq_zero hx
  have hconductance_lt_top : conductance C x < ∞ := hWalk.conductance_lt_top x
  have hconductance_ne_zero : conductance C x ≠ 0 := hWalk.conductance_ne_zero x
  have hconductance_toReal_ne_zero : (conductance C x).toReal ≠ 0 := by
    exact ENNReal.toReal_ne_zero.mpr ⟨hconductance_ne_zero, hconductance_lt_top.ne⟩
  have hentry_ne_top : ∀ y : E, C x y ≠ ∞ := by
    intro y
    apply ne_of_lt
    have hle : C x y ≤ conductance C x := by
      simpa [conductance] using (ENNReal.le_tsum y : C x y ≤ ∑' z : E, C x z)
    exact lt_of_le_of_lt hle hconductance_lt_top
  have hconductance_sum :
      ∑ y : E, (C x y).toReal = (conductance C x).toReal := by
    -- Proof comment: on a finite state space, the total conductance is the finite row sum.
    simpa [conductance] using
      (ENNReal.toReal_sum (s := Finset.univ) (f := fun y : E ↦ C x y)
        (fun y _ ↦ hentry_ne_top y)).symm
  have hrow_zero :
      ∑ y : E, (C x y).toReal * (u x - u y) = 0 := by
    -- Proof comment: unfold the net-flow identity at `x` into the explicit Ohm-law row sum.
    simpa [netFlowAt, electricalCurrent] using hnet_zero
  have hrow_expanded :
      (∑ y : E, (C x y).toReal * u x) - ∑ y : E, (C x y).toReal * u y = 0 := by
    calc
      (∑ y : E, (C x y).toReal * u x) - ∑ y : E, (C x y).toReal * u y
          = ∑ y : E, ((C x y).toReal * u x - (C x y).toReal * u y) := by
              rw [← Finset.sum_sub_distrib]
      _ = ∑ y : E, (C x y).toReal * (u x - u y) := by
            refine Finset.sum_congr rfl ?_
            intro y hy
            ring
      _ = 0 := hrow_zero
  have hweighted :
      (conductance C x).toReal * u x = ∑ y : E, (C x y).toReal * u y := by
    -- Proof comment: collect the `u x` terms on the left and rewrite their coefficient as the
    -- total conductance at `x`.
    calc
      (conductance C x).toReal * u x = (∑ y : E, (C x y).toReal) * u x := by
            rw [hconductance_sum]
      _ = ∑ y : E, (C x y).toReal * u x := by
            rw [Finset.sum_mul]
      _ = ∑ y : E, (C x y).toReal * u y := by
            linarith [hrow_expanded]
  calc
    u x = ((conductance C x).toReal)⁻¹ * ((conductance C x).toReal * u x) := by
            field_simp [hconductance_toReal_ne_zero]
    _ = ((conductance C x).toReal)⁻¹ * ∑ y : E, (C x y).toReal * u y := by
          rw [hweighted]
    _ = ∑ y : E, (((conductance C x).toReal)⁻¹ * (C x y).toReal) * u y := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro y hy
          ring
    _ = ∑ y : E, (p x y).toReal * u y := by
          refine Finset.sum_congr rfl ?_
          intro y hy
          rw [hWalk.transition_eq x y, ENNReal.toReal_div]
          ring

end

variable [MeasurableSpace E] [DiscreteMeasurableSpace E] [Fintype E]

-- Dividing Kirchhoff's zero net current identity by the total conductance at a state gives
-- the one-step averaging equation for the random walk.
/-- An electrical potential on a finite conductance network is harmonic outside the boundary
for the weighted random walk with transitions `p x y = C x y / conductance C x`. -/
theorem electricalPotential_isHarmonicOn_compl
    {p C : E → E → ℝ≥0∞} [hWalk : IsRandomWalkWithWeights p C]
    {A : Set E} {u : E → ℝ} (hu : IsElectricalPotential C A u) :
    IsHarmonicOutside (discreteMatrixKernel p) A u := by
  intro x hx
  have hsum : Summable (fun z : E ↦ (p x z).toReal * ‖u z‖) := Summable.of_finite
  refine ⟨integrable_discreteMatrixKernel_of_summable_norm hWalk.isStochastic u x hsum, ?_⟩
  rw [integral_discreteMatrixKernel_eq_tsum_of_summable_norm hWalk.isStochastic u x hsum,
    tsum_fintype]
  exact electricalPotential_average_eq (p := p) (C := C) hu hx

-- Both potentials are harmonic outside the boundary. The complement is finite and
-- irreducibility gives uniqueness for the common boundary values.
/-- On a finite conductance network whose weighted walk is irreducible with respect to counting
measure, two electrical potentials agreeing on a nonempty boundary are equal. -/
theorem electricalPotential_eq_of_eqOn_boundary_of_irreducible
    {p C : E → E → ℝ≥0∞} [hWalk : IsRandomWalkWithWeights p C]
    [Kernel.IsIrreducible (Measure.count : Measure E) (discreteMatrixKernel p)]
    {A : Set E} (hA_nonempty : A.Nonempty) {u v : E → ℝ}
    (hu : IsElectricalPotential C A u) (hv : IsElectricalPotential C A v)
    (h_eq : Set.EqOn u v A) :
    u = v :=
  (electricalPotential_isHarmonicOn_compl (p := p) hu).eq_of_eqOn_of_irreducible
    (discreteMatrixKernel_isMarkovKernel p hWalk.isStochastic) hA_nonempty (Set.toFinite Aᶜ)
    (electricalPotential_isHarmonicOn_compl (p := p) hv) h_eq

end ProbabilityTheory
