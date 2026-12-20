/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Ring

/-!
# Dual averaging with a prox penalty

A dual-averaging trajectory selects each successor by maximizing the pairing
with the average of the directions seen so far, minus a prox penalty with a
square-root weight schedule. The maximization is over the prescribed feasible set.

Adding an offset independent of the trial point expresses the same update as
the maximization of average linearized gains from past iterates, with the prox
penalty measured relative to the initial point.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization* (2004), Chapter 7.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

universe u

namespace DualAveraging

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The square-root schedule for the prox penalty at stage `k`, with positive parameters
`M` and `v`. -/
def penaltyWeight (M v : NNRealˣ) (k : ℕ) : ℝ :=
  (M : ℝ) * (Real.sqrt (v : ℝ) + Real.sqrt ((k + 1 : ℕ) : ℝ)) /
    (Real.sqrt (v : ℝ) * ((k + 1 : ℕ) : ℝ))

/-- The averaged linear functional
`y ↦ (1 / (k + 1)) ∑_{i=0}^k ⟪direction i, y⟫`
governing the stage-`k` primal update. -/
def linearFunctional (direction : ℕ → E) (k : ℕ) : StrongDual ℝ E :=
  InnerProductSpace.toDualMap ℝ E
    ((1 / ((k + 1 : ℕ) : ℝ)) •
      ∑ i ∈ Finset.range (k + 1), direction i)

/-- Evaluating the stage functional at `y` gives the mean of its pairings with the
first `k + 1` prescribed directions. -/
theorem linearFunctional_apply (direction : ℕ → E) (k : ℕ) (y : E) :
    linearFunctional direction k y =
      (1 / ((k + 1 : ℕ) : ℝ)) *
        ∑ i ∈ Finset.range (k + 1), inner ℝ (direction i) y := by
  rw [linearFunctional, InnerProductSpace.toDualMap_apply_apply, real_inner_smul_left, sum_inner]

/-- The stage-`k` prox-linear payoff evaluates the averaged direction at `y` and subtracts
the stage penalty weight times `prox y`. -/
def payoff
    (direction : ℕ → E) (prox : E → ℝ) (M v : NNRealˣ) (k : ℕ) (y : E) : ℝ :=
  linearFunctional direction k y -
    penaltyWeight M v k * prox y

/-- The history-dependent additive offset subtracts the mean pairing of the prescribed
directions with the corresponding iterates from the weighted prox value at `x0`. It is
constant in the trial point, so adding it leaves the maximizers unchanged. -/
def offset
    (direction : ℕ → E) (prox : E → ℝ) (M v : NNRealˣ) (x0 : E)
    (trajectory : ℕ → E) (k : ℕ) : ℝ :=
  penaltyWeight M v k * prox x0 -
    (1 / ((k + 1 : ℕ) : ℝ)) *
      ∑ i ∈ Finset.range (k + 1), inner ℝ (direction i) (trajectory i)

/-- The stage-`k` objective adds the history-dependent offset to the prox-linear payoff
for the prescribed directions and prox function `prox`. -/
def objective
    (direction : ℕ → E) (prox : E → ℝ) (M v : NNRealˣ) (x0 : E)
    (trajectory : ℕ → E) (k : ℕ) (y : E) : ℝ :=
  payoff direction prox M v k y +
    offset direction prox M v x0 trajectory k

/-- The primal-update objective is exactly the average linearized gain minus the scaled prox
displacement from the initial point. -/
theorem objective_apply
    (direction : ℕ → E) (prox : E → ℝ) (M v : NNRealˣ) (x0 : E)
    (trajectory : ℕ → E) (k : ℕ) (y : E) :
    objective direction prox M v x0 trajectory k y =
      (1 / ((k + 1 : ℕ) : ℝ)) *
          (∑ i ∈ Finset.range (k + 1), inner ℝ (direction i) (y - trajectory i)) -
        penaltyWeight M v k * (prox y - prox x0) := by
  calc
    objective direction prox M v x0 trajectory k y
        = (1 / ((k + 1 : ℕ) : ℝ)) *
            ∑ i ∈ Finset.range (k + 1), inner ℝ (direction i) y -
          penaltyWeight M v k * prox y +
            (penaltyWeight M v k * prox x0 -
              (1 / ((k + 1 : ℕ) : ℝ)) *
                ∑ i ∈ Finset.range (k + 1), inner ℝ (direction i) (trajectory i)) := by
          rw [objective, payoff, offset, linearFunctional_apply]
    _ = ((1 / ((k + 1 : ℕ) : ℝ)) *
            ∑ i ∈ Finset.range (k + 1), inner ℝ (direction i) y -
          (1 / ((k + 1 : ℕ) : ℝ)) *
            ∑ i ∈ Finset.range (k + 1), inner ℝ (direction i) (trajectory i)) -
          (penaltyWeight M v k * prox y -
            penaltyWeight M v k * prox x0) := by
          ring
    _ = (1 / ((k + 1 : ℕ) : ℝ)) *
          ((∑ i ∈ Finset.range (k + 1), inner ℝ (direction i) y) -
            ∑ i ∈ Finset.range (k + 1), inner ℝ (direction i) (trajectory i)) -
          penaltyWeight M v k * (prox y - prox x0) := by
          rw [← mul_sub, ← mul_sub]
    _ = (1 / ((k + 1 : ℕ) : ℝ)) *
          ∑ i ∈ Finset.range (k + 1),
            (inner ℝ (direction i) y - inner ℝ (direction i) (trajectory i)) -
          penaltyWeight M v k * (prox y - prox x0) := by
          rw [← Finset.sum_sub_distrib]
    _ = (1 / ((k + 1 : ℕ) : ℝ)) *
          ∑ i ∈ Finset.range (k + 1), inner ℝ (direction i) (y - trajectory i) -
          penaltyWeight M v k * (prox y - prox x0) := by
          congr 2
          refine Finset.sum_congr rfl ?_
          intro i hi
          exact (inner_sub_right (direction i) y (trajectory i)).symm

/-- A dual-averaging trajectory in `P0` starts at `x0` and at each stage chooses a
successor that maximizes the prox-linear payoff with parameters `M` and `v`. The prescribed
directions may be subgradients in applications. -/
structure Trajectory
    (P0 : Set E) (direction : ℕ → E) (prox : E → ℝ)
    (M v : NNRealˣ) (x0 : E) where
  /-- The feasible iterate sequence generated by the primal-update rule. -/
  x : ℕ → P0
  /-- The zeroth iterate is the prescribed initial point `x₀`. -/
  x_zero : (x 0 : E) = x0
  /-- Each successor iterate maximizes the canonical stage-`k` prox-linear payoff over `P₀`. -/
  step_isMax :
    ∀ k : ℕ, IsMaxOn (payoff direction prox M v k) P0 (x (k + 1) : E)

namespace Trajectory

/-- The ambient iterate sequence obtained by projecting each feasible iterate to `E`. -/
def iterate
    {P0 : Set E} {direction : ℕ → E} {prox : E → ℝ}
    {M v : NNRealˣ} {x0 : E}
    (scheme : Trajectory P0 direction prox M v x0) (k : ℕ) : E :=
  scheme.x k

/-- The prescribed initial point belongs to the feasible set `P₀`. -/
theorem x0_mem
    {P0 : Set E} {direction : ℕ → E} {prox : E → ℝ}
    {M v : NNRealˣ} {x0 : E}
    (scheme : Trajectory P0 direction prox M v x0) :
    x0 ∈ P0 := by
  simpa [scheme.x_zero] using (scheme.x 0).property

/-- Every iterate of a primal update scheme belongs to the feasible set `P₀`. -/
theorem iterate_mem
    {P0 : Set E} {direction : ℕ → E} {prox : E → ℝ}
    {M v : NNRealˣ} {x0 : E}
    (scheme : Trajectory P0 direction prox M v x0) (k : ℕ) :
    scheme.iterate k ∈ P0 := by
  exact (scheme.x k).property

/-- Every successor iterate belongs to the feasible set `P₀`. -/
theorem iterate_succ_mem
    {P0 : Set E} {direction : ℕ → E} {prox : E → ℝ}
    {M v : NNRealˣ} {x0 : E}
    (scheme : Trajectory P0 direction prox M v x0) (k : ℕ) :
    scheme.iterate (k + 1) ∈ P0 :=
  scheme.iterate_mem (k + 1)

/-- Each successor iterate is a feasible maximizer of the canonical stage-`k` payoff. -/
theorem step_mem_isMaxOn
    {P0 : Set E} {direction : ℕ → E} {prox : E → ℝ}
    {M v : NNRealˣ} {x0 : E}
    (scheme : Trajectory P0 direction prox M v x0) (k : ℕ) :
    scheme.iterate (k + 1) ∈ P0 ∧
      IsMaxOn (payoff direction prox M v k) P0 (scheme.iterate (k + 1)) :=
  ⟨scheme.iterate_mem (k + 1), scheme.step_isMax k⟩

/-- Each successor is a feasible maximizer of the history-dependent objective because
the offset is constant in the trial point. -/
theorem step_mem_isMaxOn_objective
    {P0 : Set E} {direction : ℕ → E} {prox : E → ℝ}
    {M v : NNRealˣ} {x0 : E}
    (scheme : Trajectory P0 direction prox M v x0) (k : ℕ) :
    scheme.iterate (k + 1) ∈ P0 ∧
      IsMaxOn
        (objective direction prox M v x0 scheme.iterate k)
        P0
        (scheme.iterate (k + 1)) := by
  have hconst :
      IsMaxOn
        (fun _ : E ↦ offset direction prox M v x0 scheme.iterate k)
        P0
        (scheme.iterate (k + 1)) :=
    isMaxOn_const
  refine ⟨scheme.iterate_mem (k + 1), ?_⟩
  simpa only [objective] using!
    (scheme.step_isMax k).add hconst

/-- Each successor iterate maximizes the history-dependent objective over `P₀`. -/
theorem step_isMaxOn_objective
    {P0 : Set E} {direction : ℕ → E} {prox : E → ℝ}
    {M v : NNRealˣ} {x0 : E}
    (scheme : Trajectory P0 direction prox M v x0) (k : ℕ) :
    IsMaxOn
      (objective direction prox M v x0 scheme.iterate k)
      P0
      (scheme.iterate (k + 1)) :=
  (scheme.step_mem_isMaxOn_objective k).2

end Trajectory

end DualAveraging

end
