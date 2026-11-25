module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.NormNum

public section

noncomputable section

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A gradient witness identifies the line derivative of `J` at `f` in direction `h`
with `inner ℝ g h`. -/
theorem HasGradientAt.hasLineDerivAt {J : H → ℝ} {f g : H} (hJ : HasGradientAt J g f) (h : H) :
    HasLineDerivAt ℝ J (inner ℝ g h) f h := by
  simpa [InnerProductSpace.toDual_apply_apply] using hJ.hasFDerivAt.hasLineDerivAt h

/-- If `J : H → ℝ` is Fréchet differentiable at `f`, then for every
`h : H` the map `τ ↦ J (f + τ • h)` is differentiable at `0` with derivative
`inner ℝ (gradient J f) h`. -/
theorem DifferentiableAt.hasDerivAt_line_inner_gradient (J : H → ℝ) (f h : H)
    (hJ : DifferentiableAt ℝ J f) :
    HasDerivAt (fun τ : ℝ ↦ J (f + τ • h)) (inner ℝ (gradient J f) h) 0 := by
  simpa [HasLineDerivAt] using hJ.hasGradientAt.hasLineDerivAt h

/-- Under differentiability at `f`, the line derivative of `J` in direction `h` is
`inner ℝ (gradient J f) h`. -/
theorem DifferentiableAt.lineDeriv_eq_inner_gradient (J : H → ℝ) (f h : H)
    (hJ : DifferentiableAt ℝ J f) :
    lineDeriv ℝ J f h = inner ℝ (gradient J f) h := by
  simpa using (hJ.hasGradientAt.hasLineDerivAt h).lineDeriv

/-- If `J` is Fréchet differentiable at the point with parameter `t` on the affine line
from `x` to `y`, the derivative of its restriction there pairs the gradient with `y - x`. -/
lemma deriv_lineMap_eq_inner_gradient (J : H → ℝ) (x y : H) (t : ℝ)
    (hJ : DifferentiableAt ℝ J (AffineMap.lineMap x y t)) :
    deriv (fun s : ℝ ↦ J (AffineMap.lineMap x y s)) t =
      inner ℝ (gradient J (AffineMap.lineMap x y t)) (y - x) := by
  -- Differentiate the composition with the affine line map.
  have hcomp :
      HasDerivAt (fun s : ℝ ↦ J (AffineMap.lineMap x y s))
        ((fderiv ℝ J (AffineMap.lineMap x y t)) (y - x)) t := by
    exact hJ.hasFDerivAt.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
  -- The Fréchet derivative of `J` is the inner product with the gradient.
  calc
    deriv (fun s : ℝ ↦ J (AffineMap.lineMap x y s)) t
        = (fderiv ℝ J (AffineMap.lineMap x y t)) (y - x) := hcomp.deriv
    _ = inner ℝ (gradient J (AffineMap.lineMap x y t)) (y - x) := by
      rw [← inner_gradient_left (f := J) (x := AffineMap.lineMap x y t) (y := y - x)]

/-- If `J` is C² at the point with parameter `t` on the affine line from `x` to `y`,
the derivative of its restriction there is the inner product of the gradient with `y - x`. -/
lemma hasDerivAt_lineMap_eq_inner_gradient (J : H → ℝ) {x y : H} {t : ℝ}
    (hJt : ContDiffAt ℝ 2 J (AffineMap.lineMap x y t)) :
    HasDerivAt (fun r : ℝ ↦ J (AffineMap.lineMap x y r))
      (inner ℝ (gradient J (AffineMap.lineMap x y t)) (y - x)) t := by
  rw [inner_gradient_left]
  exact (hJt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    AffineMap.hasDerivAt_lineMap
