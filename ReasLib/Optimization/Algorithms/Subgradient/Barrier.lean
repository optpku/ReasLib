module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Range
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

open scoped BigOperators Gradient

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The barrier subgradient penalty at iteration `k` is the sum of the square roots of
`v` and `k + 1`, divided by the square root of their product. -/
def barrierSubgradientPenaltyWeight (v : NNRealˣ) (k : ℕ) : ℝ :=
  (Real.sqrt (v : ℝ) + Real.sqrt ((k + 1 : ℕ) : ℝ)) /
    Real.sqrt ((v : ℝ) * ((k + 1 : ℕ) : ℝ))

/-- The scaled barrier gradient `∇ ψ(x) / ψ(x)` appearing in the relative-scale linearization. -/
def barrierSubgradientDirection (ψ : E → ℝ) (x : E) : E :=
  (ψ x)⁻¹ • ∇ ψ x

/-- Expanding `barrierSubgradientDirection ψ x` gives the scaled gradient
`(1 / ψ(x)) ∇ ψ(x)`. -/
theorem barrierSubgradientDirection_def (ψ : E → ℝ) (x : E) :
    barrierSubgradientDirection ψ x = (ψ x)⁻¹ • ∇ ψ x :=
  rfl

/-- The barrier subgradient objective at step `k` averages the relative-gradient linear gains
over the first `k + 1` iterates and subtracts the weighted change in `F` from `x0`. -/
def barrierSubgradientStepObjective
    {P0 : Set E} (F ψ : E → ℝ) (v : NNRealˣ) (x0 : P0) (history : ℕ → P0) (k : ℕ) :
    E → ℝ :=
  fun x ↦
    (1 / ((k : ℝ) + 1)) *
        ∑ i ∈ Finset.range (k + 1),
          inner ℝ (barrierSubgradientDirection ψ (history i : E)) (x - (history i : E)) -
      barrierSubgradientPenaltyWeight v k * (F x - F x0)

/-- Evaluating the step objective at `x` gives the mean relative-gradient linear gain
minus the penalty weight times `F x - F x0`. -/
theorem barrierSubgradientStepObjective_apply
    {P0 : Set E} (F ψ : E → ℝ) (v : NNRealˣ) (x0 : P0) (history : ℕ → P0) (k : ℕ) (x : E) :
    barrierSubgradientStepObjective F ψ v x0 history k x =
      (1 / ((k : ℝ) + 1)) *
          ∑ i ∈ Finset.range (k + 1),
            inner ℝ (barrierSubgradientDirection ψ (history i : E)) (x - (history i : E)) -
        barrierSubgradientPenaltyWeight v k * (F x - F x0) :=
  rfl

/-- A barrier subgradient method for maximizing a positive differentiable function
`ψ` over a feasible set `P₀` relative to a reference function `F` and positive parameter `v`
consists of an initial point `x₀ ∈ P₀` and a feasible iterate sequence `x_k` such that each
successor `x_{k+1}` maximizes the relative-scale step objective over `P₀`. -/
structure BarrierSubgradientMethod
    (P0 : Set E) (F ψ : E → ℝ) (v : NNRealˣ) (x0 : P0) where
  /-- The barrier function `ψ` is differentiable on `P₀`. -/
  ψ_differentiableOn : DifferentiableOn ℝ ψ P0
  /-- The barrier function `ψ` is strictly positive on `P₀`. -/
  ψ_pos : ∀ ⦃x : E⦄, x ∈ P0 → 0 < ψ x
  /-- The feasible iterate sequence `x₀, x₁, x₂, ...`. -/
  iterate : ℕ → P0
  /-- The zeroth iterate is the prescribed initial point `x₀`. -/
  iterate_zero : iterate 0 = x0
  /-- Each successor iterate `x_{k+1}` maximizes the step objective over `P₀`. -/
  step_isMax :
    ∀ k : ℕ,
      IsMaxOn
        (barrierSubgradientStepObjective F ψ v x0 iterate k)
        P0
        (iterate (k + 1) : E)

namespace BarrierSubgradientMethod

/-- The feasible iterate sequence of a barrier subgradient method viewed in the ambient space. -/
def iterateValue
    {P0 : Set E} {F ψ : E → ℝ} {v : NNRealˣ} {x0 : P0}
    (method : BarrierSubgradientMethod P0 F ψ v x0) : ℕ → E :=
  fun k ↦ (method.iterate k : E)

/-- The prescribed initial point belongs to the feasible set `P₀`. -/
theorem x0_mem
    {P0 : Set E} {F ψ : E → ℝ} {v : NNRealˣ} {x0 : P0}
    (_method : BarrierSubgradientMethod P0 F ψ v x0) :
    (x0 : E) ∈ P0 :=
  x0.property

/-- The step objective attached to a barrier subgradient method at time `k`. -/
def stepObjective
    {P0 : Set E} {F ψ : E → ℝ} {v : NNRealˣ} {x0 : P0}
    (method : BarrierSubgradientMethod P0 F ψ v x0) (k : ℕ) : E → ℝ :=
  barrierSubgradientStepObjective F ψ v x0 method.iterate k

/-- The step objective of a barrier subgradient method is the history-based objective
evaluated on its iterate sequence. -/
theorem stepObjective_def
    {P0 : Set E} {F ψ : E → ℝ} {v : NNRealˣ} {x0 : P0}
    (method : BarrierSubgradientMethod P0 F ψ v x0) (k : ℕ) :
    method.stepObjective k = barrierSubgradientStepObjective F ψ v x0 method.iterate k :=
  rfl

/-- Every iterate of a barrier subgradient method belongs to the feasible set `P₀`. -/
theorem iterate_mem
    {P0 : Set E} {F ψ : E → ℝ} {v : NNRealˣ} {x0 : P0}
    (method : BarrierSubgradientMethod P0 F ψ v x0) (k : ℕ) :
    (method.iterate k : E) ∈ P0 :=
  (method.iterate k).property

/-- Every successor iterate of a barrier subgradient method belongs to the feasible set `P₀`. -/
theorem iterates_succ_mem
    {P0 : Set E} {F ψ : E → ℝ} {v : NNRealˣ} {x0 : P0}
    (method : BarrierSubgradientMethod P0 F ψ v x0) (k : ℕ) :
    method.iterateValue (k + 1) ∈ P0 :=
  (method.iterate (k + 1)).property

end BarrierSubgradientMethod

/-- At stage `k : Fin N`, the barrier subgradient objective averages the relative-gradient
linear gains over `Finset.Iic k` and subtracts the weighted change `F x - F x0`.
Only the payoffs and history through stage `k` enter the sum. -/
def finiteBarrierSubgradientStepObjective
    {P : Set E} {N : ℕ} (F : E → ℝ) (ψ : Fin N → E → ℝ) (ν : NNRealˣ) (x0 : P)
    (history : Fin (N + 1) → P) (k : Fin N) :
    E → ℝ :=
  fun x ↦
    (1 / ((k : ℝ) + 1)) *
        (Finset.sum (Finset.Iic k) fun i ↦
          inner ℝ (barrierSubgradientDirection (ψ i) (history i.castSucc : E))
            (x - (history i.castSucc : E))) -
      barrierSubgradientPenaltyWeight ν k * (F x - F x0)

/-- Evaluating the finite-horizon step objective gives the average relative-gradient linear
gain through stage `k` minus the penalty weight times `F x - F x0`. -/
theorem finiteBarrierSubgradientStepObjective_apply
    {P : Set E} {N : ℕ} (F : E → ℝ) (ψ : Fin N → E → ℝ) (ν : NNRealˣ) (x0 : P)
    (history : Fin (N + 1) → P) (k : Fin N) (x : E) :
    finiteBarrierSubgradientStepObjective F ψ ν x0 history k x =
      (1 / ((k : ℝ) + 1)) *
          (Finset.sum (Finset.Iic k) fun i ↦
            inner ℝ (barrierSubgradientDirection (ψ i) (history i.castSucc : E))
              (x - (history i.castSucc : E))) -
        barrierSubgradientPenaltyWeight ν k * (F x - F x0) :=
  rfl

/-- A finite barrier subgradient method with horizon `N` has stage-dependent payoffs that are
differentiable and strictly positive on `P`. Its feasible trace starts at `x0`, and each
successor maximizes the averaged relative-scale step objective over `P`. The objective uses
the reference function `F` and positive penalty parameter `ν`. -/
structure FiniteBarrierSubgradientMethod
    (P : Set E) (F : E → ℝ) (ν : NNRealˣ) (N : ℕ) (ψ : Fin N → E → ℝ) (x0 : P) where
  /-- Each payoff `ψ_i` from the finite horizon is differentiable on the feasible set `P`. -/
  ψ_differentiableOn (i : Fin N) : DifferentiableOn ℝ (ψ i) P
  /-- Each payoff `ψ_i` from the finite horizon is strictly positive on the feasible set `P`. -/
  ψ_pos (i : Fin N) {x : E} (hx : x ∈ P) : 0 < ψ i x
  /-- The finite feasible iterate trace `x₀, …, x_N`. -/
  iterate : Fin (N + 1) → P
  /-- The zeroth iterate is the prescribed initial point `x₀`. -/
  iterate_zero : iterate 0 = x0
  /-- For each stage `k : Fin N`, the successor iterate `x_{k+1}` maximizes the averaged
  relative-scale objective with barrier penalty over `P`. Feasibility is carried by the subtype
  trace `iterate : Fin (N + 1) → P`. -/
  step_isMax (k : Fin N) :
    IsMaxOn
      (finiteBarrierSubgradientStepObjective F ψ ν x0 iterate k)
      P
      (iterate k.succ : E)

namespace FiniteBarrierSubgradientMethod

/-- The finite feasible iterate trace viewed in the ambient space. -/
def iterateValue
    {P : Set E} {F : E → ℝ} {ν : NNRealˣ} {N : ℕ} {ψ : Fin N → E → ℝ} {x0 : P}
    (method : FiniteBarrierSubgradientMethod P F ν N ψ x0) : Fin (N + 1) → E :=
  fun k ↦ (method.iterate k : E)

/-- The prescribed initial point belongs to the feasible set `P`. -/
theorem x0_mem
    {P : Set E} {F : E → ℝ} {ν : NNRealˣ} {N : ℕ} {ψ : Fin N → E → ℝ} {x0 : P}
    (_method : FiniteBarrierSubgradientMethod P F ν N ψ x0) :
    (x0 : E) ∈ P :=
  x0.property

/-- The step objective of a finite barrier subgradient run at stage `k : Fin N`. -/
def stepObjective
    {P : Set E} {F : E → ℝ} {ν : NNRealˣ} {N : ℕ} {ψ : Fin N → E → ℝ} {x0 : P}
    (method : FiniteBarrierSubgradientMethod P F ν N ψ x0) (k : Fin N) :
    E → ℝ :=
  finiteBarrierSubgradientStepObjective F ψ ν x0 method.iterate k

/-- The run's step objective is the history-based objective evaluated on its finite iterate trace. -/
theorem stepObjective_def
    {P : Set E} {F : E → ℝ} {ν : NNRealˣ} {N : ℕ} {ψ : Fin N → E → ℝ} {x0 : P}
    (method : FiniteBarrierSubgradientMethod P F ν N ψ x0) (k : Fin N) :
    method.stepObjective k = finiteBarrierSubgradientStepObjective F ψ ν x0 method.iterate k :=
  rfl

/-- Every iterate of a finite barrier subgradient method belongs to the feasible set `P`. -/
theorem iterate_mem
    {P : Set E} {F : E → ℝ} {ν : NNRealˣ} {N : ℕ} {ψ : Fin N → E → ℝ} {x0 : P}
    (method : FiniteBarrierSubgradientMethod P F ν N ψ x0)
    (k : Fin (N + 1)) :
    method.iterateValue k ∈ P :=
  (method.iterate k).property

/-- Every successor iterate `x_{k+1}` belongs to the feasible set `P`. -/
theorem iterates_succ_mem
    {P : Set E} {F : E → ℝ} {ν : NNRealˣ} {N : ℕ} {ψ : Fin N → E → ℝ} {x0 : P}
    (method : FiniteBarrierSubgradientMethod P F ν N ψ x0)
    (k : Fin N) :
    method.iterateValue k.succ ∈ P :=
  (method.iterate k.succ).property

/-- At each stage `k : Fin N`, the successor iterate maximizes the run's step objective over `P`. -/
theorem step_isMaxOn
    {P : Set E} {F : E → ℝ} {ν : NNRealˣ} {N : ℕ} {ψ : Fin N → E → ℝ} {x0 : P}
    (method : FiniteBarrierSubgradientMethod P F ν N ψ x0)
    (k : Fin N) :
    IsMaxOn (method.stepObjective k) P (method.iterateValue k.succ) :=
  method.step_isMax k

end FiniteBarrierSubgradientMethod
