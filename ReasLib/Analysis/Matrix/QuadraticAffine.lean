module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

/-!
# Quadratic-affine functions

A quadratic-affine function on a finite real product, together with its
evaluation and its affine-minus-quadratic normalization.
-/

open Matrix

universe u

noncomputable section

/-- The quadratic-affine function
`x ↦ (1 / 2) xᵀ A x + bᵀ x + c` on a finite real product, specializing to a coordinate space
`ℝⁿ` for a finite index type. -/
public noncomputable def quadratic_affine_function {ι : Type u} [Fintype ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) : (ι → ℝ) → ℝ :=
  fun x ↦ (1 / 2 : ℝ) * dotProduct x (A *ᵥ x) + dotProduct b x + c

/-- Evaluating `quadratic_affine_function A b c` at `x` gives
`(1 / 2) xᵀ A x + bᵀ x + c`. -/
@[simp] public theorem quadratic_affine_function_apply {ι : Type u} [Fintype ι]
    (A : Matrix ι ι ℝ) (b x : ι → ℝ) (c : ℝ) :
    quadratic_affine_function A b c x =
      (1 / 2 : ℝ) * dotProduct x (A *ᵥ x) + dotProduct b x + c := by
  classical
  rfl

/-- Rewriting the affine-minus-quadratic integrand
`yᵀ x - ((1 / 2) xᵀ A x + bᵀ x + c)` gives the quadratic objective
`-(1 / 2) xᵀ A x - (b - y)ᵀ x - c`. -/
public lemma quadraticAffineObjective_rewrite {ι : Type u} [Fintype ι]
    (A : Matrix ι ι ℝ) (b y x : ι → ℝ) (c : ℝ) :
    dotProduct y x - quadratic_affine_function A b c x =
      (-(1 / 2 : ℝ)) * dotProduct x (A *ᵥ x) - dotProduct (b - y) x - c := by
  rw [quadratic_affine_function_apply, sub_dotProduct]
  ring_nf


section

variable {ι : Type u} [Fintype ι]

/-- A Hermitian real matrix can be moved across the coordinate dot product. -/
public lemma dotProduct_mulVec_swap_of_isHermitian
    (A : Matrix ι ι ℝ) (hHerm : A.IsHermitian) (u v : (ι → ℝ)) :
    dotProduct u (A *ᵥ v) = dotProduct (A *ᵥ u) v := by
  -- Replace the left action by the transpose action, then use Hermitian symmetry.
  have htranspose : Aᵀ *ᵥ u = A *ᵥ u := by
    simpa using congrArg (fun M : Matrix ι ι ℝ ↦ M *ᵥ u) hHerm
  calc
    dotProduct u (A *ᵥ v) = dotProduct (Aᵀ *ᵥ u) v := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose (A := Aᵀ) (x := u),
        Matrix.transpose_transpose]
    _ = dotProduct (A *ᵥ u) v := by
      rw [htranspose]

end

section

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- At a solution of the stationarity equation, the concave quadratic objective equals
its value at that solution minus the quadratic remainder. -/
public lemma rewrittenQuadraticObjective_completeSquare
    (A : Matrix ι ι ℝ) (b y : (ι → ℝ)) (c : ℝ) (xStar x : (ι → ℝ))
    (hHerm : A.IsHermitian) (hxStar : A *ᵥ xStar = y - b) :
    (-(1 / 2 : ℝ)) * dotProduct x (A *ᵥ x) - dotProduct (b - y) x - c =
      ((-(1 / 2 : ℝ)) * dotProduct xStar (A *ᵥ xStar) - dotProduct (b - y) xStar - c) -
        (1 / 2 : ℝ) * dotProduct (x - xStar) (A *ᵥ (x - xStar)) := by
  -- Rewrite the mixed terms using the stationarity equation at `xStar`.
  have hcross₁ : dotProduct x (A *ᵥ xStar) = dotProduct (y - b) x := by
    calc
      dotProduct x (A *ᵥ xStar) = dotProduct x (y - b) := by
        simpa [hxStar]
      _ = dotProduct (y - b) x := by
        rw [dotProduct_comm]
  have hcross₂ : dotProduct xStar (A *ᵥ x) = dotProduct (y - b) x := by
    rw [dotProduct_mulVec_swap_of_isHermitian A hHerm xStar x, hxStar]
  have hself : dotProduct xStar (A *ᵥ xStar) = dotProduct (y - b) xStar := by
    calc
      dotProduct xStar (A *ᵥ xStar) = dotProduct xStar (y - b) := by
        simpa [hxStar]
      _ = dotProduct (y - b) xStar := by
        rw [dotProduct_comm]
  have hexpand :
      dotProduct (x - xStar) (A *ᵥ (x - xStar)) =
        dotProduct x (A *ᵥ x) - dotProduct x (A *ᵥ xStar) -
          dotProduct xStar (A *ᵥ x) + dotProduct xStar (A *ᵥ xStar) := by
    -- Expand the quadratic remainder into the four standard bilinear terms.
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    ring_nf
  -- Expand the remainder term and collect the quadratic, linear, and constant pieces.
  rw [sub_dotProduct, sub_dotProduct, hexpand]
  rw [hcross₁, hcross₂, hself]
  rw [sub_dotProduct, sub_dotProduct]
  ring_nf

end

/-- Along a kernel ray of a real matrix, the affine-minus-quadratic objective
is an affine function of the scalar parameter. -/
public lemma quadraticAffineObjective_on_kernel_ray
    {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b y v : (EuclideanSpace ℝ (Fin n))) (c α : ℝ) (hv : A *ᵥ v = 0) :
    dotProduct y (α • v) - quadratic_affine_function A b c (α • v) =
      α * dotProduct (y - b) v - c := by
  have hsub : b.ofLp - y.ofLp = -((y - b).ofLp) := by
    ext i
    simp
  -- Rewrite the objective once, then use the kernel hypothesis to kill the quadratic term.
  rw [quadraticAffineObjective_rewrite, Matrix.mulVec_smul, hv, smul_zero, dotProduct_zero,
    mul_zero, dotProduct_smul, hsub, neg_dotProduct]
  rw [show α • -((y - b).ofLp ⬝ᵥ v.ofLp) = α * -((y - b).ofLp ⬝ᵥ v.ofLp) by rfl]
  ring

end
