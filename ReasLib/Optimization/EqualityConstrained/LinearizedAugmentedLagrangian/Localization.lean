module

public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Data.NNReal.Defs
public import Mathlib.Topology.MetricSpace.Thickening

public section

namespace LALM.Localization

/-- The deterministic initial-potential bound adds a gradient-radius term and
two penalty-scaled corrections to the initial objective value. -/
@[expose] noncomputable def initialPotentialBound (initialObjective : ℝ)
    (gradientBound : NNReal) (delta rho multiplierBound : NNRealˣ)
    (multiplierPrimalCoefficient : ℝ) : ℝ :=
  initialObjective + gradientBound * delta +
    4 * multiplierBound ^ 2 / rho + (multiplierPrimalCoefficient / rho) * delta ^ 2

/-- The initial-potential bound adds the gradient bound times the step radius,
four times the squared multiplier bound divided by the penalty, and the
multiplier-primal coefficient times the squared step radius divided by the penalty. -/
theorem initialPotentialBound_def (initialObjective : ℝ) (gradientBound : NNReal)
    (delta rho multiplierBound : NNRealˣ) (multiplierPrimalCoefficient : ℝ) :
    initialPotentialBound initialObjective gradientBound delta rho multiplierBound
        multiplierPrimalCoefficient =
      initialObjective + gradientBound * delta +
        4 * multiplierBound ^ 2 / rho + (multiplierPrimalCoefficient / rho) * delta ^ 2 := rfl

/-- The deterministic objective threshold adds the squared multiplier bound
divided by twice the penalty to the initial-potential bound. -/
@[expose] noncomputable def objectiveBound (potentialBound : ℝ)
    (rho multiplierBound : NNRealˣ) : ℝ :=
  potentialBound + multiplierBound ^ 2 / (2 * rho)

/-- The difference between the deterministic objective threshold and the
initial-potential bound is given by the multiplier correction. -/
theorem objectiveBound_def (potentialBound : ℝ) (rho multiplierBound : NNRealˣ) :
    objectiveBound potentialBound rho multiplierBound =
      potentialBound + multiplierBound ^ 2 / (2 * rho) := rfl

/-- The joint objective–feasibility sublevel consists of points whose objective
value is at most the threshold and whose residual norm is at most twice the
multiplier bound divided by the penalty. -/
@[expose] def sublevel {X Y : Type*} [Norm Y] (f : X → ℝ) (c : X → Y)
    (threshold : ℝ) (rho multiplierBound : NNRealˣ) : Set X :=
  {x | f x ≤ threshold ∧ ‖c x‖ ≤ 2 * multiplierBound / rho}

/-- Membership in the joint sublevel is equivalent to satisfying both the
objective threshold and the residual norm bound. -/
theorem mem_sublevel {X Y : Type*} [Norm Y] (f : X → ℝ) (c : X → Y)
    (threshold : ℝ) (rho multiplierBound : NNRealˣ) (x : X) :
    x ∈ sublevel f c threshold rho multiplierBound ↔
      f x ≤ threshold ∧ ‖c x‖ ≤ 2 * multiplierBound / rho := Iff.rfl

/-- The region condition requires the closed step-radius thickening of the
joint objective–feasibility sublevel to lie inside the given region. -/
@[expose] def RegionCondition {X Y : Type*} [PseudoEMetricSpace X] [Norm Y]
    (f : X → ℝ) (c : X → Y) (threshold : ℝ) (delta rho multiplierBound : NNRealˣ)
    (region : Set X) : Prop :=
  Metric.cthickening (delta : ℝ) (sublevel f c threshold rho multiplierBound) ⊆ region

/-- The region condition is equivalent to containment of the closed
step-radius thickening of the joint sublevel in the region. -/
theorem regionCondition_iff {X Y : Type*} [PseudoEMetricSpace X] [Norm Y]
    (f : X → ℝ) (c : X → Y) (threshold : ℝ) (delta rho multiplierBound : NNRealˣ)
    (region : Set X) :
    RegionCondition f c threshold delta rho multiplierBound region ↔
      Metric.cthickening (delta : ℝ) (sublevel f c threshold rho multiplierBound) ⊆ region :=
  Iff.rfl

end LALM.Localization

end
