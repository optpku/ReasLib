/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.AugmentedMinimizers
public import ReasLib.Optimization.Algorithms.ADMM.GeometricGrowth
public import ReasLib.Optimization.Algorithms.ADMM.ProjectionCycleTrajectory
public import Mathlib.Analysis.InnerProductSpace.PiL2
import ReasLib.Optimization.Algorithms.ADMM.SupportedCycle
import ReasLib.Analysis.Convex.MaxSquare
import ReasLib.Optimization.Problems.ADMM.ConsensusOptimality
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite convex objectives for periodic and growing ADMM trajectories

An orthogonally symmetric strict projection cycle yields continuous,
finite, closed convex piecewise-quadratic objectives with unique
unit-penalty block minimizers. The original cycle is realized by a
periodic trajectory with positive constant objective sum. If a phase
has nonzero residual, another pair of objectives realizes expanding
phase rays. For an expansion factor `κ > 1`, the residual norm grows
as `κ^k` and the objective sum as `κ^(2*k)`. Both constructions
have a zero-valued primal optimum and a KKT triple at the origin.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace ConsensusADMM.FiniteObjectivesAndGrowth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A finite closed convex piecewise-quadratic objective that is continuous, vanishes
at zero, is nonnegative, and has unique finite unit-penalty augmented minimizers. -/
structure ObjectiveData (f : E → ℝ) : Prop where
  piecewiseQuadratic : IsFiniteClosedConvexPiecewiseQuadratic f
  continuous : Continuous f
  zero : f 0 = 0
  nonnegative : ∀ x, 0 ≤ f x
  uniqueMinimizers : UniqueAugmentedMinimizers f

/-- In a finite-dimensional real inner product space, two certified objectives give
unique finite minimizers for both unit-penalty consensus ADMM blocks at every center
and multiplier. The second block uses the first-block orientation with the multiplier
negated. -/
theorem ObjectiveData.hasUniqueBlockMinimizers
    [FiniteDimensional ℝ E] {f g : E → ℝ}
    (hf : ObjectiveData f)
    (hg : ObjectiveData g) :
    HasUniqueBlockMinimizers (Function.toEReal f) (Function.toEReal g) := by
  refine ⟨hf.uniqueMinimizers, ?_⟩
  intro center dual
  have h := hg.uniqueMinimizers center (-dual)
  have identity (z : E) :
      inner ℝ (-dual) (z - center) + ‖z - center‖ ^ 2 / 2 =
        inner ℝ dual (center - z) + ‖center - z‖ ^ 2 / 2 := by
    rw [show z - center = -(center - z) by abel,
      inner_neg_left, inner_neg_right, norm_neg, neg_neg]
  simpa only [identity] using h

variable [FiniteDimensional ℝ E]

/-- In finite dimension, a nonnegative finite closed convex piecewise-quadratic objective
vanishing at zero is continuous and has unique finite unit-penalty augmented minimizers
for every center and multiplier. -/
def objectiveData_of_nonnegative (f : E → ℝ)
    (hf : IsFiniteClosedConvexPiecewiseQuadratic f) (h0 : f 0 = 0)
    (hpos : ∀ x, 0 ≤ f x) : ObjectiveData f := by
  have hc : Continuous f := continuousOn_univ.mp (hf.1.continuousOn isOpen_univ)
  exact ⟨hf, hc, h0, hpos, uniqueAugmented_of_nonnegative f hc hf.1 h0 hpos⟩

variable {N : ℕ} [NeZero N]

/-- A strict projection cycle with orthogonal cyclic symmetry, at least two phases, and
positive multiplier step is realized by two certified finite objectives. The prescribed
ADMM trajectory has unique updates, positive exact period dividing the phase count,
and a positive constant post-update objective sum. The origin satisfies the KKT
conditions and is primal optimal with objective sum zero. -/
theorem periodic (γ : ℝ) (η ν : ZMod N → E) (hN : 2 ≤ N) (hγ : 0 < γ)
    (hstrict : IsStrictProjectionCycle γ η ν)
    (hsym : ProjectionCycle.HasOrthogonalCyclicSymmetry η ν) :
    ∃ f g : E → ℝ, ObjectiveData f ∧ ObjectiveData g ∧
      IsTrajectory γ (Function.toEReal f) (Function.toEReal g) (ProjectionCycle.xSequence γ η ν)
        (ProjectionCycle.ySequence η) (ProjectionCycle.dualSequence ν) ∧
      HasUniqueUpdates (Function.toEReal f) (Function.toEReal g) (ProjectionCycle.xSequence γ η ν)
        (ProjectionCycle.ySequence η) (ProjectionCycle.dualSequence ν) ∧
      (∃ p : ℕ, 0 < p ∧ p ∣ N ∧ HasExactPeriod p (ProjectionCycle.xSequence γ η ν)
        (ProjectionCycle.ySequence η) (ProjectionCycle.dualSequence ν)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ k,
        f (ProjectionCycle.xSequence γ η ν (k + 1)) +
          g (ProjectionCycle.ySequence η (k + 1)) = c) ∧
      IsKKT (Function.toEReal f) (Function.toEReal g) 0 0 0 ∧
      IsPrimalMinimizer (Function.toEReal f) (Function.toEReal g) 0 ∧ f 0 + g 0 = 0 := by
  obtain ⟨hsymX, hsymY⟩ := projectionCycleSupportFamilies_hasOrthogonalCyclicSymmetry
    γ η ν hsym
  obtain ⟨αX, hαX, hselfX, hactiveX⟩ := cyclicSupport_activeForm
    (ProjectionCycle.xVertex γ η ν) (ProjectionCycle.firstNormal γ η ν) hstrict.1 hsymX
  obtain ⟨αY, hαY, hselfY, hactiveY⟩ := cyclicSupport_activeForm
    η (ProjectionCycle.secondNormal γ ν) hstrict.2 hsymY
  obtain ⟨f, hfpw, hf0, hfpos, hfray⟩ := maxSquareObjective_spec
    (ProjectionCycle.xVertex γ η ν) (ProjectionCycle.firstNormal γ η ν)
    αX hαX hselfX hactiveX
  obtain ⟨g, hgpw, hg0, hgpos, hgray⟩ := maxSquareObjective_spec
    η (ProjectionCycle.secondNormal γ ν) αY hαY hselfY hactiveY
  have hfsupport := fun i z ↦ (hfray 1 zero_le_one i).2 z
  have hgsupport := fun i z ↦ (hgray 1 zero_le_one i).2 z
  simp only [one_smul] at hfsupport hgsupport
  obtain ⟨htrajectory, hunique⟩ := ofRealSupportedCycle_updates γ η ν f g hγ hfsupport hgsupport
  obtain ⟨hkkt, _, hprimal⟩ := ofRealOriginOptimality f g hf0 hg0 hfpos hgpos
  refine ⟨f, g, objectiveData_of_nonnegative f hfpw hf0 hfpos,
    objectiveData_of_nonnegative g hgpw hg0 hgpos, htrajectory, hunique,
    IsProjectionCycle.minimalPeriod_dvd γ η ν hN hγ hstrict.isProjectionCycle,
    ⟨αX / 2 + αY / 2, by positivity, ?_⟩, hkkt, hprimal, by rw [hf0, hg0, add_zero]⟩
  intro k
  have hfval := (hfray 1 zero_le_one (k : ZMod N)).1
  have hgval := (hgray 1 zero_le_one (k : ZMod N)).1
  simpa only [one_smul, one_pow, one_mul, ProjectionCycle.xSequence_succ,
    ProjectionCycle.ySequence_succ] using congrArg₂ (· + ·) hfval hgval

open GeometricGrowth in
/-- A strict projection cycle with orthogonal cyclic symmetry, positive multiplier step,
and a nonzero residual at some phase yields two certified finite objectives and an
expansion factor greater than one. The prescribed ADMM phase rays have unique updates
and retain the scaled predecessor initialization. The residual norm and objective sum
grow at the expansion factor and its square, respectively, with positive coefficients.
The origin satisfies the KKT conditions and is primal optimal with objective sum zero. -/
theorem growth (γ : ℝ) (η ν : ZMod N → E) (hγ : 0 < γ)
    (hstrict : IsStrictProjectionCycle γ η ν)
    (hnonzero : ∃ i, ProjectionCycle.residual γ ν i ≠ 0)
    (hsym : ProjectionCycle.HasOrthogonalCyclicSymmetry η ν) :
    ∃ f g : E → ℝ, ∃ κ c_r c_f : ℝ,
      ObjectiveData f ∧ ObjectiveData g ∧ 1 < κ ∧ 0 < c_r ∧ 0 < c_f ∧
      IsTrajectory γ (Function.toEReal f) (Function.toEReal g)
        (sequence κ (vertex γ κ η ν)) (sequence κ η) (sequence κ ν) ∧
      HasUniqueUpdates (Function.toEReal f) (Function.toEReal g)
        (sequence κ (vertex γ κ η ν)) (sequence κ η) (sequence κ ν) ∧
      (∀ k, ‖sequence κ (vertex γ κ η ν) (k + 1) - sequence κ η (k + 1)‖ =
        c_r * κ ^ k) ∧
      (∀ k, f (sequence κ (vertex γ κ η ν) (k + 1)) +
        g (sequence κ η (k + 1)) = c_f * κ ^ (2 * k)) ∧
      IsKKT (Function.toEReal f) (Function.toEReal g) 0 0 0 ∧
      IsPrimalMinimizer (Function.toEReal f) (Function.toEReal g) 0 ∧ f 0 + g 0 = 0 := by
  obtain ⟨κ, hκ, hfirst, hsecond, i, hi⟩ := expanding_data γ η ν hstrict hnonzero
  have hκpos : 0 < κ := zero_lt_one.trans hκ
  obtain ⟨hsymX, hsymY, hsymR⟩ := symmetry γ κ η ν hsym
  obtain ⟨U, hU⟩ := hsymR
  have hnorm (j : ZMod N) : ‖residual γ κ ν j‖ = ‖residual γ κ ν 0‖ := by
    have h := cyclicInner_eq_zeroPhase (residual γ κ ν) (residual γ κ ν) U hU j
    simp only [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (residual γ κ ν j), norm_nonneg (residual γ κ ν 0)]
  have hrpos : 0 < ‖residual γ κ ν 0‖ := by
    rw [← hnorm i]
    exact norm_pos_iff.mpr hi
  obtain ⟨αX, hαX, hselfX, hactiveX⟩ := cyclicSupport_activeForm
    (vertex γ κ η ν) (firstNormal γ κ η ν) hfirst hsymX
  obtain ⟨αY, hαY, hselfY, hactiveY⟩ := cyclicSupport_activeForm
    η (secondNormal γ κ ν) hsecond hsymY
  obtain ⟨f, hfpw, hf0, hfpos, hfray⟩ := maxSquareObjective_spec
    (vertex γ κ η ν) (firstNormal γ κ η ν) αX hαX hselfX hactiveX
  obtain ⟨g, hgpw, hg0, hgpos, hgray⟩ := maxSquareObjective_spec
    η (secondNormal γ κ ν) αY hαY hselfY hactiveY
  obtain ⟨htrajectory, hunique⟩ := supported_updates γ κ η ν f g hγ hκpos
    (fun t ht i ↦ (hfray t ht i).2) (fun t ht i ↦ (hgray t ht i).2)
  obtain ⟨hkkt, _, hprimal⟩ := ofRealOriginOptimality f g hf0 hg0 hfpos hgpos
  refine ⟨f, g, κ, ‖residual γ κ ν 0‖, αX / 2 + αY / 2,
    objectiveData_of_nonnegative f hfpw hf0 hfpos,
    objectiveData_of_nonnegative g hgpw hg0 hgpos, hκ, hrpos, by positivity,
    htrajectory, hunique, ?_, ?_, hkkt, hprimal, by rw [hf0, hg0, add_zero]⟩
  · intro k
    rw [sequence_succ hκpos.ne', sequence_succ hκpos.ne', ← smul_sub,
      vertex, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hκpos.le _), hnorm]
    exact mul_comm _ _
  · intro k
    rw [sequence_succ hκpos.ne', sequence_succ hκpos.ne',
      (hfray _ (pow_nonneg hκpos.le _) _).1, (hgray _ (pow_nonneg hκpos.le _) _).1]
    rw [Nat.mul_comm 2 k, pow_mul]
    ring

end ConsensusADMM.FiniteObjectivesAndGrowth

namespace ConsensusADMM.IsStrictProjectionCycle

open ProjectionCycle

/-- An orthogonally symmetric strict projection cycle in Euclidean space with at least
two phases, a positive multiplier step, and a nonzero residual at some phase gives two
pairs of continuous finite closed convex piecewise-quadratic objectives. One pair
realizes the original periodic trajectory with constant positive objective sum. The
other realizes perturbed phase rays along which the residual and objective sum grow
geometrically. Each pair has unique finite block minimizers at every input, a
zero-valued origin KKT triple, and the origin as a primal optimum. -/
theorem finiteObjectivesAndGrowth {N d : ℕ} (γ : ℝ)
    (η ν : ZMod N → EuclideanSpace ℝ (Fin d)) (hN : 2 ≤ N) (hγ : 0 < γ)
    (hcycle : IsStrictProjectionCycle γ η ν)
    (hnonzero : ∃ i, residual γ ν i ≠ 0)
    (hsym : HasOrthogonalCyclicSymmetry η ν) :
    (∃ f g : EuclideanSpace ℝ (Fin d) → ℝ,
      IsFiniteClosedConvexPiecewiseQuadratic f ∧
      IsFiniteClosedConvexPiecewiseQuadratic g ∧ Continuous f ∧ Continuous g ∧
      HasUniqueBlockMinimizers (Function.toEReal f) (Function.toEReal g) ∧
      IsTrajectory γ (Function.toEReal f) (Function.toEReal g) (xSequence γ η ν) (ySequence η)
        (dualSequence ν) ∧
      HasUniqueUpdates (Function.toEReal f) (Function.toEReal g) (xSequence γ η ν) (ySequence η)
        (dualSequence ν) ∧
      (∃ p : ℕ, 0 < p ∧ p ∣ N ∧
        HasExactPeriod p (xSequence γ η ν) (ySequence η) (dualSequence ν)) ∧
      (∃ c : ℝ, 0 < c ∧
        ∀ k, f (xSequence γ η ν (k + 1)) + g (ySequence η (k + 1)) = c) ∧
      IsKKT (Function.toEReal f) (Function.toEReal g) 0 0 0 ∧
      IsPrimalMinimizer (Function.toEReal f) (Function.toEReal g) 0 ∧ f 0 + g 0 = 0) ∧
    (∃ f g : EuclideanSpace ℝ (Fin d) → ℝ, ∃ κ c_r c_f : ℝ,
      IsFiniteClosedConvexPiecewiseQuadratic f ∧
      IsFiniteClosedConvexPiecewiseQuadratic g ∧ Continuous f ∧ Continuous g ∧
      HasUniqueBlockMinimizers (Function.toEReal f) (Function.toEReal g) ∧ 1 < κ ∧ 0 < c_r ∧ 0 < c_f ∧
      IsTrajectory γ (Function.toEReal f) (Function.toEReal g)
        (GeometricGrowth.sequence κ (GeometricGrowth.vertex γ κ η ν))
        (GeometricGrowth.sequence κ η) (GeometricGrowth.sequence κ ν) ∧
      HasUniqueUpdates (Function.toEReal f) (Function.toEReal g)
        (GeometricGrowth.sequence κ (GeometricGrowth.vertex γ κ η ν))
        (GeometricGrowth.sequence κ η) (GeometricGrowth.sequence κ ν) ∧
      (GeometricGrowth.sequence κ η 0, GeometricGrowth.sequence κ ν 0) =
        (κ⁻¹ • η (-1), κ⁻¹ • ν (-1)) ∧
      (∀ k,
        (GeometricGrowth.sequence κ (GeometricGrowth.vertex γ κ η ν) (k + 1),
          GeometricGrowth.sequence κ η (k + 1), GeometricGrowth.sequence κ ν (k + 1)) =
        (κ ^ k • GeometricGrowth.vertex γ κ η ν (k : ZMod N),
          κ ^ k • η (k : ZMod N), κ ^ k • ν (k : ZMod N))) ∧
      (∀ k, ‖GeometricGrowth.sequence κ (GeometricGrowth.vertex γ κ η ν) (k + 1) -
        GeometricGrowth.sequence κ η (k + 1)‖ = c_r * κ ^ k) ∧
      (∀ k, f (GeometricGrowth.sequence κ (GeometricGrowth.vertex γ κ η ν) (k + 1)) +
        g (GeometricGrowth.sequence κ η (k + 1)) = c_f * κ ^ (2 * k)) ∧
      IsKKT (Function.toEReal f) (Function.toEReal g) 0 0 0 ∧
      IsPrimalMinimizer (Function.toEReal f) (Function.toEReal g) 0 ∧ f 0 + g 0 = 0) := by
  have hN₀ : NeZero N := ⟨by omega⟩
  constructor
  · obtain ⟨f, g, hf, hg, htrajectory, hunique, hperiod, hvalue, hkkt, hprimal, hzero⟩ :=
      @FiniteObjectivesAndGrowth.periodic _ _ _ _ N hN₀ γ η ν hN hγ hcycle hsym
    exact ⟨f, g, hf.piecewiseQuadratic, hg.piecewiseQuadratic, hf.continuous, hg.continuous,
      hf.hasUniqueBlockMinimizers hg, htrajectory, hunique, hperiod, hvalue, hkkt,
      hprimal, hzero⟩
  · obtain ⟨f, g, κ, c_r, c_f, hf, hg, hκ, hcr, hcf, htrajectory, hunique,
        hresidual, hvalue, hkkt, hprimal, hzero⟩ :=
      @FiniteObjectivesAndGrowth.growth _ _ _ _ N hN₀ γ η ν hγ hcycle hnonzero hsym
    refine ⟨f, g, κ, c_r, c_f, hf.piecewiseQuadratic, hg.piecewiseQuadratic,
      hf.continuous, hg.continuous, hf.hasUniqueBlockMinimizers hg, hκ, hcr, hcf,
      htrajectory, hunique, ?_, ?_, hresidual, hvalue, hkkt, hprimal, hzero⟩
    · simp [GeometricGrowth.sequence]
    · intro k
      simp only [GeometricGrowth.sequence_succ (zero_lt_one.trans hκ).ne']

end ConsensusADMM.IsStrictProjectionCycle
