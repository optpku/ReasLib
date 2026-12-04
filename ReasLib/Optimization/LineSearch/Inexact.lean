/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Optimization.LineSearch.Profile
public import ReasLib.Optimization.LineSearch.Goldstein
public import ReasLib.Optimization.LineSearch.Wolfe
public import ReasLib.Analysis.Calculus.Gradient.Riesz

/-!
# Inexact line search with Goldstein or weak Wolfe–Powell acceptance

An inexact line-search run records iterates, directions, step lengths, and
certified gradients. At an iterate whose gradient norm exceeds the stopping
tolerance, the direction has negative slope and the step satisfies either
the Goldstein or the weak Wolfe–Powell inequalities before updating the
iterate along the search ray.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 2.
-/

@[expose] public section

variable {Point : Type*} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point]

/-- An accepted inexact line-search step from `xk` along `dk` with steplength `αk`.

The Goldstein branch uses `LineSearch.Goldstein.IsAcceptable` for the search profile
`LineSearch.profile f xk dk` and the initial slope datum `inner ℝ gk dk`. The
weak Wolfe–Powell branch uses coefficients `WolfePowellParameters ρ σ`, sufficient decrease
from the current slope `inner ℝ gk dk`, and a lower curvature bound on the next slope
`inner ℝ gNext dk`. -/
def InexactLineSearchAcceptance
    (f : Point → ℝ)
    (xk gk gNext dk : Point)
    (αk : ℝ) : Prop :=
  (∃ ρ : ℝ,
      LineSearch.Goldstein.IsAcceptable
        (LineSearch.profile f xk dk)
        (inner ℝ gk dk)
        ρ αk) ∨
    (∃ ρ σ : ℝ,
      WolfePowellParameters ρ σ ∧
        0 < αk ∧
        f (xk + αk • dk) ≤
          f (xk + (0 : ℝ) • dk) + ρ * αk * inner ℝ gk dk ∧
        σ * inner ℝ gk dk ≤ inner ℝ gNext dk)

/-- Expanding `InexactLineSearchAcceptance` gives exactly the explicit Goldstein-rule
or weak Wolfe–Powell inequalities on the objective values and supplied directional slopes. -/
theorem inexactLineSearchAcceptance_iff
    {f : Point → ℝ}
    {xk gk gNext dk : Point}
    {αk : ℝ} :
    InexactLineSearchAcceptance f xk gk gNext dk αk ↔
      (∃ ρ : ℝ,
        0 < ρ ∧
        ρ < 1 / 2 ∧
        0 < αk ∧
        f (xk + αk • dk) ≤ f xk + ρ * αk * inner ℝ gk dk ∧
        f xk + (1 - ρ) * αk * inner ℝ gk dk ≤ f (xk + αk • dk)) ∨
      (∃ ρ σ : ℝ,
        0 < ρ ∧
        ρ < σ ∧
        σ < 1 ∧
        0 < αk ∧
        f (xk + αk • dk) ≤ f xk + ρ * αk * inner ℝ gk dk ∧
        σ * inner ℝ gk dk ≤ inner ℝ gNext dk) := by
  constructor
  · intro h_accept
    rcases h_accept with h_goldstein | h_wolfe
    · rcases h_goldstein with ⟨ρ, hρ⟩
      rcases LineSearch.Goldstein.IsAcceptable.iff.mp hρ with ⟨h_parameters, hα, h_upper, h_lower⟩
      rcases goldsteinParameters_iff.mp h_parameters with ⟨hρ_pos, hρ_lt⟩
      rw [LineSearch.profile_zero, LineSearch.profile_apply] at h_upper h_lower
      exact Or.inl ⟨ρ, hρ_pos, hρ_lt, hα, h_upper, h_lower⟩
    · rcases h_wolfe with ⟨ρ, σ, h_parameters, hα, h_decrease, h_curvature⟩
      rcases wolfePowellParameters_iff.mp h_parameters with ⟨hρ_pos, hρ_lt_sigma, hσ_lt⟩
      refine Or.inr ⟨ρ, σ, hρ_pos, hρ_lt_sigma, hσ_lt, hα, ?_, h_curvature⟩
      simpa only [zero_smul, add_zero] using h_decrease
  · rintro (⟨ρ, hρ_pos, hρ_lt, hα, h_upper, h_lower⟩ |
      ⟨ρ, σ, hρ_pos, hρ_lt_sigma, hσ_lt, hα, h_decrease, h_curvature⟩)
    · left
      refine ⟨ρ, LineSearch.Goldstein.IsAcceptable.iff.mpr ?_⟩
      refine ⟨goldsteinParameters_iff.mpr ⟨hρ_pos, hρ_lt⟩, hα, ?_, ?_⟩
      · rw [LineSearch.profile_zero, LineSearch.profile_apply]
        exact h_upper
      · rw [LineSearch.profile_zero, LineSearch.profile_apply]
        exact h_lower
    · right
      refine ⟨ρ, σ, wolfePowellParameters_iff.mpr ⟨hρ_pos, hρ_lt_sigma, hσ_lt⟩,
        hα, ?_, h_curvature⟩
      simpa only [zero_smul, add_zero] using h_decrease

/-- An inexact line-search trajectory for unconstrained optimization on a real inner-product
space starts at `x0`, uses a tolerance `0 ≤ ε`, and records a chosen gradient field `g` for
`f` along the iterates. The stopping test at `x k` is `‖g (x k)‖ ≤ ε`. If `ε < ‖g (x k)‖`,
the trajectory records a descent direction `d k`, a positive steplength `α k` accepted by
the Goldstein or weak Wolfe–Powell rule, and the update `x (k + 1) = x k + α k • d k`. -/
structure InexactLineSearchData (f : Point → ℝ) (g : Point → Point) where
  /-- The tolerance for the gradient-norm stopping test. -/
  ε : ℝ
  /-- The prescribed starting point. -/
  x0 : Point
  /-- The sequence of iterates. -/
  x : ℕ → Point
  /-- The search direction at each iterate. -/
  d : ℕ → Point
  /-- The steplength at each iterate. -/
  α : ℕ → ℝ
  /-- The stopping tolerance is nonnegative. -/
  epsilon_nonneg : 0 ≤ ε
  /-- The iterate at index zero is the prescribed starting point. -/
  x_zero : x 0 = x0
  /-- The chosen field gives a gradient vector of the objective at every iterate. -/
  gradientAt : ∀ k : ℕ, HasGradientVectorAt f (g (x k)) (x k)
  /-- When the gradient norm exceeds the tolerance, the direction has negative slope. -/
  descentDirection :
    ∀ k : ℕ, ε < ‖g (x k)‖ → inner ℝ (g (x k)) (d k) < 0
  /-- When the gradient norm exceeds the tolerance, the steplength satisfies the Goldstein
  or weak Wolfe–Powell rule using the recorded endpoint gradients. -/
  lineSearch :
    ∀ k : ℕ, ε < ‖g (x k)‖ →
      InexactLineSearchAcceptance f (x k) (g (x k)) (g (x (k + 1))) (d k) (α k)
  /-- When the gradient norm exceeds the tolerance, the next iterate adds the scaled
  search direction to the current iterate. -/
  update :
    ∀ k : ℕ, ε < ‖g (x k)‖ → x (k + 1) = x k + α k • d k

/-- A callable inexact line-search trajectory for `f` and its chosen gradient field `g`,
with a gradient-norm stopping test and Goldstein or weak Wolfe–Powell acceptance at each
index where the gradient norm exceeds the tolerance. -/
def InexactLineSearchMethod (f : Point → ℝ) (g : Point → Point) : Type _ :=
  InexactLineSearchData f g

variable {f : Point → ℝ} {g : Point → Point}

/-- Regard inexact line-search data as a method with the same iterates and laws. -/
def InexactLineSearchData.toMethod (data : InexactLineSearchData f g) :
    InexactLineSearchMethod f g :=
  data

namespace InexactLineSearchMethod

/-- Construct a trajectory from its tolerance, starting point, iterates, directions and
steplengths, with gradient certificates at all indices and descent, acceptance and update
laws wherever the gradient norm exceeds the tolerance. -/
def mk
    (ε : ℝ) (x0 : Point) (x d : ℕ → Point) (α : ℕ → ℝ)
    (epsilon_nonneg : 0 ≤ ε) (x_zero : x 0 = x0)
    (gradientAt : ∀ k : ℕ, HasGradientVectorAt f (g (x k)) (x k))
    (descentDirection : ∀ k : ℕ, ε < ‖g (x k)‖ → inner ℝ (g (x k)) (d k) < 0)
    (lineSearch : ∀ k : ℕ, ε < ‖g (x k)‖ →
      InexactLineSearchAcceptance f (x k) (g (x k)) (g (x (k + 1))) (d k) (α k))
    (update : ∀ k : ℕ, ε < ‖g (x k)‖ → x (k + 1) = x k + α k • d k) :
    InexactLineSearchMethod f g :=
  (InexactLineSearchData.mk ε x0 x d α epsilon_nonneg x_zero gradientAt
    descentDirection lineSearch update).toMethod

/-- The tolerance for the gradient-norm stopping test. -/
def ε (A : InexactLineSearchMethod f g) : ℝ :=
  InexactLineSearchData.ε A

/-- The prescribed starting point. -/
def x0 (A : InexactLineSearchMethod f g) : Point :=
  InexactLineSearchData.x0 A

/-- The sequence of iterates. -/
def x (A : InexactLineSearchMethod f g) : ℕ → Point :=
  InexactLineSearchData.x A

/-- The search direction at each iterate. -/
def d (A : InexactLineSearchMethod f g) : ℕ → Point :=
  InexactLineSearchData.d A

/-- The steplength at each iterate. -/
def α (A : InexactLineSearchMethod f g) : ℕ → ℝ :=
  InexactLineSearchData.α A

/-- The stopping tolerance is nonnegative. -/
theorem epsilon_nonneg (A : InexactLineSearchMethod f g) : 0 ≤ A.ε :=
  InexactLineSearchData.epsilon_nonneg A

/-- The iterate at index zero is the prescribed starting point. -/
theorem x_zero (A : InexactLineSearchMethod f g) : A.x 0 = A.x0 :=
  InexactLineSearchData.x_zero A

/-- The chosen field gives a gradient vector of the objective at every iterate. -/
theorem gradientAt (A : InexactLineSearchMethod f g) :
    ∀ k : ℕ, HasGradientVectorAt f (g (A.x k)) (A.x k) :=
  InexactLineSearchData.gradientAt A

/-- When the gradient norm exceeds the tolerance, the direction has negative slope. -/
theorem descentDirection (A : InexactLineSearchMethod f g) :
    ∀ k : ℕ, A.ε < ‖g (A.x k)‖ → inner ℝ (g (A.x k)) (A.d k) < 0 :=
  InexactLineSearchData.descentDirection A

/-- When the gradient norm exceeds the tolerance, the steplength satisfies the Goldstein
or weak Wolfe–Powell rule using the recorded endpoint gradients. -/
theorem lineSearch (A : InexactLineSearchMethod f g) :
    ∀ k : ℕ, A.ε < ‖g (A.x k)‖ →
      InexactLineSearchAcceptance f (A.x k) (g (A.x k)) (g (A.x (k + 1))) (A.d k) (A.α k) :=
  InexactLineSearchData.lineSearch A

/-- When the gradient norm exceeds the tolerance, the next iterate adds the scaled
search direction to the current iterate. -/
theorem update (A : InexactLineSearchMethod f g) :
    ∀ k : ℕ, A.ε < ‖g (A.x k)‖ → A.x (k + 1) = A.x k + A.α k • A.d k :=
  InexactLineSearchData.update A

/-- The iterate sequence of an inexact line-search method. -/
def iterates (A : InexactLineSearchMethod f g) : ℕ → Point :=
  A.x

/-- An inexact line-search method evaluates as its sequence of iterates. -/
instance instCoeFun : CoeFun (InexactLineSearchMethod f g) (fun _ ↦ ℕ → Point) where
  coe := iterates

/-- Evaluating an inexact line-search method as a function returns its iterate sequence. -/
theorem coe_apply (A : InexactLineSearchMethod f g) (k : ℕ) :
    A k = A.x k :=
  rfl

/-- The stopping test at iterate `A k` compares its gradient norm with the tolerance. -/
def terminatedAt (A : InexactLineSearchMethod f g) (k : ℕ) : Prop :=
  ‖g (A k)‖ ≤ A.ε

/-- Unfolding `terminatedAt` gives the gradient-norm stopping test at the current iterate
`A k`. -/
theorem terminatedAt_iff (A : InexactLineSearchMethod f g) (k : ℕ) :
    A.terminatedAt k ↔ ‖g (A k)‖ ≤ A.ε :=
  Iff.rfl

/-- When the gradient norm at `A k` exceeds the tolerance, the direction is a descent
direction, the steplength is accepted, and the next iterate adds the scaled direction. -/
theorem step (A : InexactLineSearchMethod f g) (k : ℕ)
    (h_continue : A.ε < ‖g (A k)‖) :
    inner ℝ (g (A k)) (A.d k) < 0 ∧
      InexactLineSearchAcceptance
        f (A k) (g (A k)) (g (A (k + 1))) (A.d k) (A.α k) ∧
      A (k + 1) = A k + A.α k • A.d k :=
  ⟨A.descentDirection k h_continue, A.lineSearch k h_continue, A.update k h_continue⟩

/-- When the gradient norm exceeds the tolerance, the direction has negative slope, the
steplength satisfies the explicit Goldstein or weak Wolfe–Powell inequalities, and the next
iterate adds the scaled direction. -/
theorem stepSpec (A : InexactLineSearchMethod f g) (k : ℕ)
    (h_continue : A.ε < ‖g (A k)‖) :
    inner ℝ (g (A k)) (A.d k) < 0 ∧
      ((∃ ρ : ℝ,
          0 < ρ ∧
          ρ < 1 / 2 ∧
          0 < A.α k ∧
          f (A k + A.α k • A.d k) ≤ f (A k) + ρ * A.α k * inner ℝ (g (A k)) (A.d k) ∧
          f (A k) + (1 - ρ) * A.α k * inner ℝ (g (A k)) (A.d k) ≤
            f (A k + A.α k • A.d k)) ∨
        (∃ ρ σ : ℝ,
          0 < ρ ∧
          ρ < σ ∧
          σ < 1 ∧
          0 < A.α k ∧
          f (A k + A.α k • A.d k) ≤ f (A k) + ρ * A.α k * inner ℝ (g (A k)) (A.d k) ∧
          σ * inner ℝ (g (A k)) (A.d k) ≤ inner ℝ (g (A (k + 1))) (A.d k))) ∧
      A (k + 1) = A k + A.α k • A.d k := by
  rcases A.step k h_continue with ⟨h_desc, h_accept, h_update⟩
  exact ⟨h_desc, (inexactLineSearchAcceptance_iff.mp h_accept), h_update⟩

end InexactLineSearchMethod
