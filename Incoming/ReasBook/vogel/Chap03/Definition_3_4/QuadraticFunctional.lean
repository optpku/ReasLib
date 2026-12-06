/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Optimization.LineSearch.QuadraticAffine
public import ReasLib.Optimization.LineSearch.DescentDirection
public import ReasLib.Optimization.LineSearch.ExactStep
public import Mathlib.Analysis.Matrix.PosDef
import ReasLib.Analysis.Matrix.EuclideanAction

/-!
# Affine quadratic functionals

A quadratic functional admits an affine quadratic representation with a symmetric
matrix. Positive definiteness gives strict convexity, a unique inverse-form
minimizer, and an exact negative-gradient step on the nonnegative ray.
-/

public section

noncomputable section

namespace QuadraticOptimization

universe u

variable {n : Type u} [Fintype n]

/- vogel | Chap03.Definition_3_4 | ComputationalMethodsInverseProblems_Vogel_2002.Chap03.Definition_3_4.QuadraticFunctional
A map is a quadratic functional when it admits an affine quadratic representation
with a symmetric matrix part.
-/
#check (_root_.Matrix.IsQuadraticAffine : (EuclideanSpace ℝ n → ℝ) → Prop)

#check (_root_.Matrix.isQuadraticAffine_iff : ∀ (J : EuclideanSpace ℝ n → ℝ),
  Matrix.IsQuadraticAffine J ↔
    ∃ (c : ℝ) (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ),
      A.IsSymm ∧ J = quadraticObjective A b c)

#check (_root_.quadraticObjective :
  Matrix n n ℝ → EuclideanSpace ℝ n → ℝ → EuclideanSpace ℝ n → ℝ)

variable [DecidableEq n]

#check (_root_.Matrix.quadraticAffine_apply :
  ∀ (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n) (c : ℝ) (f : EuclideanSpace ℝ n),
    quadraticObjective A b c f =
      c + inner ℝ b f + (1 / 2 : ℝ) * inner ℝ (A.toEuclideanLin f) f)

#check (_root_.Matrix.inner_toEuclideanLin_eq_inner_transpose :
  ∀ (A : Matrix n n ℝ) (x y : EuclideanSpace ℝ n),
    inner ℝ (A.toEuclideanLin x) y = inner ℝ x (A.transpose.toEuclideanLin y))

#check (_root_.Matrix.hasFDerivAt_half_inner_toEuclideanLin :
  ∀ (A : Matrix n n ℝ) (_ : A.IsSymm) (f : EuclideanSpace ℝ n),
    HasFDerivAt
      (fun x : EuclideanSpace ℝ n ↦ (1 / 2 : ℝ) * inner ℝ (A.toEuclideanLin x) x)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n) (A.toEuclideanLin f)) f)

#check (_root_.Matrix.fderiv_quadraticObjective :
  ∀ (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n) (c : ℝ) (_ : A.IsSymm) (f : EuclideanSpace ℝ n),
    fderiv ℝ (quadraticObjective A b c) f =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n) (b + A.toEuclideanLin f))

#check (_root_.hasGradientAt_quadraticObjective :
  ∀ (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n) (c : ℝ) (_ : A.IsSymm) (f : EuclideanSpace ℝ n),
    HasGradientAt (quadraticObjective A b c) (A.toEuclideanLin f + b) f)

#check (_root_.gradient_quadraticObjective :
  ∀ (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n) (c : ℝ) (_ : A.IsSymm) (f : EuclideanSpace ℝ n),
    gradient (quadraticObjective A b c) f = A.toEuclideanLin f + b)

#check (_root_.Matrix.hessian_quadraticObjective_apply :
  ∀ (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n) (c : ℝ) (_ : A.IsSymm) (f h : EuclideanSpace ℝ n),
    hessian (quadraticObjective A b c) f h = A.toEuclideanLin h)

#check (_root_.Matrix.quadraticMinimizer : Matrix n n ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n)

#check (_root_.Matrix.quadraticMinimizer_stationary :
  ∀ (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n) (_ : A.PosDef),
    b + A.toEuclideanLin (A.quadraticMinimizer b) = 0)

#check (_root_.quadraticObjective_eq_at_reference_add_gradient_displacement :
  ∀ (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n) (c : ℝ) (_ : A.IsSymm) (f h : EuclideanSpace ℝ n),
    quadraticObjective A b c (f + h) =
      quadraticObjective A b c f + dotProduct (gradient (quadraticObjective A b c) f).ofLp h.ofLp +
        (1 / 2 : ℝ) * dotProduct h.ofLp (A.mulVec h.ofLp))

#check (_root_.Matrix.quadraticObjective_add_of_stationary :
  ∀ (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n) (c : ℝ) {f h : EuclideanSpace ℝ n}
    (_ : A.IsSymm) (_ : b + A.toEuclideanLin f = 0),
    quadraticObjective A b c (f + h) =
      quadraticObjective A b c f + (1 / 2 : ℝ) * inner ℝ (A.toEuclideanLin h) h)

#check (_root_.Matrix.inner_toEuclideanLin_nonneg_of_posSemidef :
  ∀ (A : Matrix n n ℝ) (_ : A.PosSemidef) (f : EuclideanSpace ℝ n),
    0 ≤ inner ℝ (A.toEuclideanLin f) f)

#check (@_root_.Matrix.PosDef.inner_toEuclideanLin_self_pos n _ _ :
  ∀ {A : Matrix n n ℝ} (_ : A.PosDef) {f : EuclideanSpace ℝ n} (_ : f ≠ 0),
    0 < inner ℝ (A.toEuclideanLin f) f)

#check (_root_.Matrix.strictConvexOn_quadraticObjective_of_posDef :
  ∀ (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n) (c : ℝ) (_ : A.PosDef),
    StrictConvexOn ℝ Set.univ (quadraticObjective A b c))

#check (_root_.Matrix.isMinOn_quadraticObjective_of_posDef :
  ∀ (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n) (c : ℝ) (_ : A.PosDef),
    IsMinOn (quadraticObjective A b c) Set.univ (A.quadraticMinimizer b))

#check (_root_.Matrix.eq_quadraticMinimizer_of_isMinOn_of_posDef :
  ∀ (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n) (c : ℝ) (_ : A.PosDef)
    {f : EuclideanSpace ℝ n} (_ : IsMinOn (quadraticObjective A b c) Set.univ f),
    f = A.quadraticMinimizer b)

#check (_root_.LineSearch.profile_quadraticObjective_negGradient :
  ∀ (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n) (c : ℝ) (_ : A.IsSymm) (f : EuclideanSpace ℝ n),
    let g := b + A.toEuclideanLin f
    LineSearch.profile (quadraticObjective A b c) f (-g) =
      fun τ : ℝ ↦ quadraticObjective A b c f - τ * ‖g‖ ^ 2 +
        (1 / 2 : ℝ) * τ ^ 2 * inner ℝ (A.toEuclideanLin g) g)

#check (_root_.LineSearch.isMinOn_profile_quadraticObjective_negGradient :
  ∀ (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n) (c : ℝ) (_ : A.PosDef) (f : EuclideanSpace ℝ n),
    let g := b + A.toEuclideanLin f
    IsMinOn (LineSearch.profile (quadraticObjective A b c) f (-g)) (Set.Ici (0 : ℝ))
      (‖g‖ ^ 2 / inner ℝ (A.toEuclideanLin g) g))

/-- The affine quadratic functional `f ↦ c + inner ℝ b f + (1 / 2) * inner ℝ (A f) f`
associated to the vector `b` and matrix `A`. -/
@[expose] def quadraticFunctional (c : ℝ) (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ) :
    EuclideanSpace ℝ n → ℝ := quadraticObjective A b c

/-- The defining formula for `quadraticFunctional`. -/
theorem quadraticFunctional_def (c : ℝ) (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ)
    (f : EuclideanSpace ℝ n) :
    quadraticFunctional c b A f =
      c + inner ℝ b f + (1 / 2 : ℝ) * inner ℝ (A.toEuclideanLin f) f :=
  Matrix.quadraticAffine_apply A b c f

/-- If `A` is symmetric, then the gradient of `quadraticFunctional c b A` is
`f ↦ b + A.toEuclideanLin f`. -/
theorem gradient_quadraticFunctional (c : ℝ) (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ)
    (hA : A.IsSymm) (f : EuclideanSpace ℝ n) :
    gradient (quadraticFunctional c b A) f = b + A.toEuclideanLin f := by
  simpa only [quadraticFunctional, add_comm (A.toEuclideanLin f) b] using
    gradient_quadraticObjective A b c hA f

/-- The inverse candidate `-(A⁻¹).toEuclideanLin b` for the equation `A f = -b`. -/
@[expose]
def quadraticFunctionalMinimizer (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ) :
    EuclideanSpace ℝ n :=
  A.quadraticMinimizer b

/-- The canonical minimizer satisfies the stationary equation for the quadratic
gradient. -/
theorem quadraticFunctionalMinimizer_isCriticalPoint
    (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ) (hspd : A.PosDef) :
    b + A.toEuclideanLin (quadraticFunctionalMinimizer b A) = 0 :=
  A.quadraticMinimizer_stationary b hspd

/-- Translating a symmetric quadratic functional by
any critical point leaves only the pure quadratic remainder. -/
theorem quadraticFunctional_translate_eq_base_add_half_inner
    (c : ℝ) (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ)
    {f0 h : EuclideanSpace ℝ n} (hA : A.IsSymm)
    (hcrit : b + A.toEuclideanLin f0 = 0) :
    quadraticFunctional c b A (f0 + h) =
      quadraticFunctional c b A f0 + (1 / 2 : ℝ) * inner ℝ (A.toEuclideanLin h) h :=
  A.quadraticObjective_add_of_stationary b c hA hcrit

/-- If `A` is positive definite, then `quadraticFunctional c b A` is strictly
convex on `Set.univ`. -/
theorem strictConvexOn_quadraticFunctional_of_posDef
    (c : ℝ) (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ) (hspd : A.PosDef) :
    StrictConvexOn ℝ Set.univ (quadraticFunctional c b A) :=
  A.strictConvexOn_quadraticObjective_of_posDef b c hspd

/-- Profiling a quadratic functional along the negative gradient
direction produces a scalar quadratic polynomial in the step length. -/
theorem profile_quadraticFunctional_negGradient
    (c : ℝ) (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ)
    (hA : A.IsSymm) (f : EuclideanSpace ℝ n) :
    let g := b + A.toEuclideanLin f
    LineSearch.profile (quadraticFunctional c b A) f (-g) =
      fun τ : ℝ ↦
        quadraticFunctional c b A f - τ * ‖g‖ ^ 2 +
          (1 / 2 : ℝ) * τ ^ 2 * inner ℝ (A.toEuclideanLin g) g :=
  LineSearch.profile_quadraticObjective_negGradient A b c hA f

/-- For the steepest-descent direction `-(b + A.toEuclideanLin f)`, the exact
line-search step of a positive-definite quadratic functional is
`‖b + A.toEuclideanLin f‖ ^ 2 /
inner ℝ (A.toEuclideanLin (b + A.toEuclideanLin f)) (b + A.toEuclideanLin f)`.
-/
theorem exactLineSearchStep_quadraticFunctional
    (c : ℝ) (b : EuclideanSpace ℝ n) (A : Matrix n n ℝ) (hspd : A.PosDef)
    (f : EuclideanSpace ℝ n) :
    IsMinOn
      (LineSearch.profile (quadraticFunctional c b A) f (-(b + A.toEuclideanLin f)))
      (Set.Ici (0 : ℝ))
      (‖b + A.toEuclideanLin f‖ ^ 2 /
        inner ℝ (A.toEuclideanLin (b + A.toEuclideanLin f)) (b + A.toEuclideanLin f)) :=
  LineSearch.isMinOn_profile_quadraticObjective_negGradient A b c hspd f

end QuadraticOptimization
