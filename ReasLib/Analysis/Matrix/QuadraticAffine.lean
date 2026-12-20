/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang, Yifan Bai
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ContDiff.MatrixMulVec
public import ReasLib.Analysis.Calculus.LSmooth
public import ReasLib.Analysis.Normed.Lp.Dual
public import ReasLib.Analysis.Matrix.OperatorNorm
public import ReasLib.Analysis.Matrix.Positive
public import ReasLib.Analysis.Calculus.Gradient.Hessian
import ReasLib.Analysis.Matrix.EuclideanAction
import ReasLib.Analysis.Convex.GradientMonotonicity
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Quadratic-affine functions

A quadratic-affine function on a finite real product, together with its
evaluation and its affine-minus-quadratic normalization. On Euclidean space
we compute its derivatives and identify its minimizer for a positive-definite matrix.
-/

open Matrix

universe u

noncomputable section

/-- The quadratic-affine function
`x ↦ (1 / 2) xᵀ A x + bᵀ x + c` on a finite real product, specializing to a coordinate space
`ℝⁿ` for a finite index type. -/
@[expose] public noncomputable def quadratic_affine_function {ι : Type u} [Fintype ι]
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


@[expose] public section

open Matrix
open WithLp (ofLp toLp)
open scoped RealInnerProductSpace
open scoped Matrix

noncomputable section

section

variable {ι : Type u} [Fintype ι]

/-- The quadratic-affine function `x ↦ (1 / 2) xᵀ A x + bᵀ x + c` on the canonical `WithLp p` model of a finite real product. -/
def quadratic_affine_function_on_lp (p : ENNReal) (A : Matrix ι ι ℝ) (b : (ι → ℝ))
    (c : ℝ) : WithLp p (ι → ℝ) → ℝ :=
  quadratic_affine_function A b c ∘ ofLp

-- Proof sketch: `quadratic_affine_function_on_lp p A b c` is the Chapter 4 owner quadratic
-- precomposed with `WithLp.ofLp`, so evaluation at `x` unfolds directly to the coordinate formula
-- applied to `ofLp x`.
/-- Evaluating `quadratic_affine_function_on_lp p A b c` at `x` applies the coordinate quadratic-affine function to `ofLp x`. -/
@[simp] theorem quadratic_affine_function_on_lp_apply (p : ENNReal)
    (A : Matrix ι ι ℝ) (b : (ι → ℝ)) (c : ℝ) (x : WithLp p (ι → ℝ)) :
    quadratic_affine_function_on_lp p A b c x = quadratic_affine_function A b c (ofLp x) :=
  rfl

/-- The quadratic polynomial `x ↦ xᵀ A x + bᵀ x + c` on a finite real Euclidean space. -/
def quadratic_affine_function_unscaled
    (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  dotProduct x.ofLp (A.mulVec x.ofLp) + dotProduct b.ofLp x.ofLp + c

/-- Evaluating the unscaled quadratic-affine function at `x` gives
`xᵀ A x + bᵀ x + c`. -/
theorem quadratic_affine_function_unscaled_apply
    (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    quadratic_affine_function_unscaled A b c x =
      dotProduct x.ofLp (A.mulVec x.ofLp) + dotProduct b.ofLp x.ofLp + c :=
  rfl

/-- The quadratic polynomial `x ↦ xᵀ A x + bᵀ x + c` is smooth on the entire Euclidean space. -/
theorem quadratic_affine_function_unscaled_contDiff
    (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ) :
    ContDiff ℝ ⊤ (quadratic_affine_function_unscaled A b c) := by
  have hcoord : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ ι ↦ x.ofLp) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).toContinuousLinearMap.contDiff
  have hmulVec : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ ι ↦ A.mulVec x.ofLp) :=
    contDiff_matrix_mulVec (f := fun _ ↦ A) contDiff_const hcoord
  have hlinear : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ ι ↦ dotProduct b.ofLp x.ofLp) :=
    contDiff_dotProduct (f := fun _ ↦ b.ofLp) contDiff_const hcoord
  exact ((contDiff_dotProduct hcoord hmulVec).add hlinear).add contDiff_const

section

variable [DecidableEq ι]

-- Proof sketch: identify the `p = 2` coordinate model with `EuclideanSpace ℝ ι`; the quadratic
-- term becomes the Euclidean pairing against `A.toEuclideanLin`, and the linear term becomes the
-- standard inner product with `b`.
/-- The coordinate quadratic-affine function at `p = 2` is the intrinsic Euclidean quadratic
`x ↦ (1 / 2) ⟪A.toEuclideanLin x, x⟫ + ⟪b, x⟫`. -/
@[simp] theorem quadratic_affine_function_on_lp_two_apply_eq
    (A : Matrix ι ι ℝ) (b x : EuclideanSpace ℝ ι) :
    quadratic_affine_function_on_lp (2 : ENNReal) A b.ofLp 0 x =
      (1 / 2 : ℝ) * ⟪A.toEuclideanLin x, x⟫ + ⟪b, x⟫ := by
  have hAx : ⟪A.toEuclideanLin x, x⟫ = x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
    change ⟪((A.toLpLin 2 2) : WithLp 2 (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι) x, x⟫ = _
    simpa [Matrix.toLpLin_apply] using EuclideanSpace.inner_toLp_toLp (A *ᵥ x.ofLp) x.ofLp
  have hbx : ⟪b, x⟫ = x.ofLp ⬝ᵥ b.ofLp := by
    simpa using (EuclideanSpace.inner_eq_star_dotProduct b x)
  rw [quadratic_affine_function_on_lp_apply, quadratic_affine_function_apply, hAx, hbx]
  simp [dotProduct_comm]

/-- On a finite real Euclidean space, the quadratic-affine function with coefficients
`A`, `b`, and `c` evaluates to `c + ⟪b, x⟫ + (1 / 2) * ⟪A.toEuclideanLin x, x⟫`. -/
theorem Matrix.quadraticAffine_apply
    (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    quadratic_affine_function_on_lp 2 A b.ofLp c x =
      c + ⟪b, x⟫ + (1 / 2 : ℝ) * ⟪A.toEuclideanLin x, x⟫ := by
  calc
    _ = quadratic_affine_function_on_lp 2 A b.ofLp 0 x + c := by
      simp only [quadratic_affine_function_on_lp_apply, quadratic_affine_function_apply, add_zero]
    _ = _ := by
      rw [quadratic_affine_function_on_lp_two_apply_eq]
      ring

end

/-- A function on a finite real Euclidean space is quadratic-affine if it is represented
by a constant, a linear coefficient vector, and a symmetric quadratic coefficient matrix. -/
def Matrix.IsQuadraticAffine (J : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∃ (c : ℝ) (b : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ),
    A.IsSymm ∧ J = quadratic_affine_function_on_lp 2 A b.ofLp c

/-- Quadratic-affine representability is equivalent to the existence of a constant, a
Euclidean linear coefficient vector, and a symmetric matrix giving the function. -/
theorem Matrix.isQuadraticAffine_iff (J : EuclideanSpace ℝ ι → ℝ) :
    Matrix.IsQuadraticAffine J ↔
      ∃ (c : ℝ) (b : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ),
        A.IsSymm ∧ J = quadratic_affine_function_on_lp 2 A b.ofLp c :=
  Iff.rfl

section

-- Proof sketch: the quadratic derivative is organized through the bounded bilinear owner
-- `dotProduct`; turning it into a continuous bilinear map lets the main proof use the standard
-- `hasFDerivAt_of_bilinear` calculus route instead of repeated coordinate expansions.
/-- the coordinate dot product, packaged as a continuous bilinear map
on `ι → ℝ`. -/
private abbrev dotProductContinuousBilin : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
  ((((↑(LinearMap.toContinuousLinearMap : (((ι → ℝ) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (ι → ℝ) →L[ℝ] ℝ))) :
      (((ι → ℝ) →ₗ[ℝ] ℝ) →ₗ[ℝ] (ι → ℝ) →L[ℝ] ℝ)) ∘ₗ dotProductBilin ℝ ℝ).toContinuousLinearMap)

-- Proof sketch: first differentiate the coordinate quadratic on `ι → ℝ`; bilinearity gives the
-- two raw derivative terms, and symmetry of `A` collapses them to the single functional against
-- `A *ᵥ x + b`.
/-- the Fréchet derivative of the coordinate quadratic-affine map is
the dot-product functional with coefficient `A *ᵥ x + b`. -/
private theorem quadratic_affine_function_coordinate_hasFDerivAt
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) (b : (ι → ℝ)) (c : ℝ) (x : (ι → ℝ)) :
    HasFDerivAt (quadratic_affine_function A b c)
      (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ (A *ᵥ x + b))) x := by
  have hHerm : A.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.IsSymm] using hA
  have hquadRaw :
      HasFDerivAt (fun y : (ι → ℝ) ↦ dotProduct y (A *ᵥ y))
        ((dotProductContinuousBilin.precompR (ι → ℝ) x A.mulVecLin.toContinuousLinearMap) +
          (dotProductContinuousBilin.precompL (ι → ℝ) (ContinuousLinearMap.id ℝ (ι → ℝ)) (A *ᵥ x))) x := by
    -- Differentiate the bilinear pairing `y ↦ dotProduct y (A *ᵥ y)` through its two inputs.
    simpa [dotProductContinuousBilin] using
      (ContinuousLinearMap.hasFDerivAt_of_bilinear
        (B := dotProductContinuousBilin)
        (ContinuousLinearMap.id ℝ (ι → ℝ)).hasFDerivAt A.mulVecLin.toContinuousLinearMap.hasFDerivAt :
        HasFDerivAt (fun y : (ι → ℝ) ↦ dotProductContinuousBilin y (A *ᵥ y)) _ x)
  have hquad :
      HasFDerivAt (fun y : (ι → ℝ) ↦ (1 / 2 : ℝ) * dotProduct y (A *ᵥ y))
        ((1 / 2 : ℝ) •
          ((dotProductContinuousBilin.precompR (ι → ℝ) x A.mulVecLin.toContinuousLinearMap) +
            (dotProductContinuousBilin.precompL (ι → ℝ) (ContinuousLinearMap.id ℝ (ι → ℝ)) (A *ᵥ x)))) x := by
    -- Scaling by `1 / 2` preserves the derivative and prepares the symmetry cancellation.
    convert! hquadRaw.const_smul (1 / 2 : ℝ) using 1 <;> rfl
  have hlin :
      HasFDerivAt (fun y : (ι → ℝ) ↦ dotProduct b y)
        (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ b)) x := by
    -- The linear term already is its own derivative.
    convert!
      (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ b)).hasFDerivAt using 1 <;> rfl
  have hsum := (hquad.add hlin).add_const c
  have hsum' :
      HasFDerivAt
        (fun z : (ι → ℝ) ↦
          ((fun y : (ι → ℝ) ↦ (1 / 2 : ℝ) * dotProduct y (A *ᵥ y)) + fun y ↦ dotProduct b y) z + c)
        (((1 / 2 : ℝ) •
          ((dotProductContinuousBilin.precompR (ι → ℝ) x A.mulVecLin.toContinuousLinearMap) +
            (dotProductContinuousBilin.precompL (ι → ℝ) (ContinuousLinearMap.id ℝ (ι → ℝ)) (A *ᵥ x)))) +
          LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ b)) x := by
    -- Rewrite the derivative into the standard `scaled quadratic part + linear part` shape.
    simpa [smul_add] using hsum
  have hderiv_eq :
      (((1 / 2 : ℝ) •
          ((dotProductContinuousBilin.precompR (ι → ℝ) x A.mulVecLin.toContinuousLinearMap) +
            (dotProductContinuousBilin.precompL (ι → ℝ) (ContinuousLinearMap.id ℝ (ι → ℝ)) (A *ᵥ x)))) +
        LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ b)) =
        LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ (A *ᵥ x + b)) := by
    -- Symmetry turns the two bilinear contributions into the same functional against `A *ᵥ x`.
    ext v
    have hswap : dotProduct x (A *ᵥ v) = dotProduct (A *ᵥ x) v :=
      dotProduct_mulVec_swap_of_isHermitian A hHerm x v
    simp [dotProductContinuousBilin, hswap, dotProduct_comm, add_comm]
    ring
  rw [hderiv_eq] at hsum'
  -- The function side is exactly the coordinate quadratic-affine owner from Chapter 4.
  convert! hsum' using 1 <;> rfl

-- Proof sketch: compose the coordinate derivative formula with `WithLp.ofLp`; the composite
-- functional is precisely the Chapter 1 pairing owner `lpPairingDual`.
/-- on `WithLp p (ι → ℝ)`, the derivative of the quadratic-affine map
is the pairing functional `lpPairingDual p (A *ᵥ ofLp x + b)`. -/
private theorem quadratic_affine_function_on_lp_hasFDerivAt
    (p : ENNReal) [Fact (1 ≤ p)]
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) (b : (ι → ℝ)) (c : ℝ) (x : WithLp p (ι → ℝ)) :
    HasFDerivAt (quadratic_affine_function_on_lp p A b c)
      (LinearMap.toContinuousLinearMap (lpPairingDual p (A *ᵥ ofLp x + b))) x := by
  have hcoord := quadratic_affine_function_coordinate_hasFDerivAt A hA b c (ofLp x)
  have hcomp := hcoord.comp x (PiLp.hasFDerivAt_ofLp (𝕜 := ℝ) p x)
  have hderiv_eq :
      (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ (A *ᵥ ofLp x + b))).comp
          (PiLp.continuousLinearEquiv p ℝ (fun _ : ι ↦ ℝ)).toContinuousLinearMap =
        LinearMap.toContinuousLinearMap (lpPairingDual p (A *ᵥ ofLp x + b)) := by
    -- Composing with `ofLp` turns the coordinate dot product into the canonical pairing dual.
    ext v
    simp [PiLp.coe_continuousLinearEquiv, lpPairingDual_apply, dotProduct_comm, add_comm]
  rw [hderiv_eq] at hcomp
  simpa [quadratic_affine_function_on_lp] using hcomp

-- Proof sketch: subtract the two explicit derivative formulas, rewrite the difference as a single
-- `lpPairingDual`, and use Proposition 1.9 to identify its operator norm with the `ℓ_q` norm of
-- `A.toLpLin p q (x - y)`.
/-- the norm of the derivative difference equals the `ℓ_q` norm of
`A.toLpLin p q (x - y)`. -/
private theorem quadratic_affine_function_on_lp_fderiv_sub_norm_eq
    (p q : ENNReal) [DecidableEq ι] [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) (b : (ι → ℝ)) (c : ℝ) (x y : WithLp p (ι → ℝ)) :
    ‖fderiv ℝ (quadratic_affine_function_on_lp p A b c) x -
        fderiv ℝ (quadratic_affine_function_on_lp p A b c) y‖ =
      ‖A.toLpLin p q (x - y)‖ := by
  rw [(quadratic_affine_function_on_lp_hasFDerivAt p A hA b c x).fderiv,
    (quadratic_affine_function_on_lp_hasFDerivAt p A hA b c y).fderiv]
  have hpairing_sub :
      lpPairingDual p (A *ᵥ ofLp x + b) - lpPairingDual p (A *ᵥ ofLp y + b) =
        lpPairingDual p (A *ᵥ (ofLp x - ofLp y)) := by
    -- The affine shift `b` cancels, leaving the pairing against `A *ᵥ (x - y)`.
    ext v
    suffices
        dotProduct (ofLp v) (A *ᵥ ofLp x + b) - dotProduct (ofLp v) (A *ᵥ ofLp y + b) =
          dotProduct (ofLp v) (A *ᵥ (ofLp x - ofLp y)) by
      simpa [lpPairingDual_apply] using this
    rw [Matrix.mulVec_sub, dotProduct_sub, dotProduct_add, dotProduct_add]
    ring
  have hclm_sub :
      LinearMap.toContinuousLinearMap (lpPairingDual p (A *ᵥ ofLp x + b)) -
          LinearMap.toContinuousLinearMap (lpPairingDual p (A *ᵥ ofLp y + b)) =
        LinearMap.toContinuousLinearMap (lpPairingDual p (A *ᵥ (ofLp x - ofLp y))) :=
    congrArg LinearMap.toContinuousLinearMap hpairing_sub
  have hdual :
      dualNorm (lpPairingDual p (A *ᵥ (ofLp x - ofLp y))) =
        ‖toLp q (A *ᵥ (ofLp x - ofLp y))‖ :=
    by
      have hdualConj :
          dualNorm (lpPairingDual p (A *ᵥ (ofLp x - ofLp y))) =
            ‖toLp (ENNReal.conjExponent p) (A *ᵥ (ofLp x - ofLp y))‖ :=
        dualNorm_lpPairingDual_eq_conjExponent_lp_norm (p := p) (A *ᵥ (ofLp x - ofLp y))
      have hconj : p.conjExponent = q := by
        exact ENNReal.HolderConjugate.conjExponent_eq
      rw [hconj] at hdualConj
      exact hdualConj
  rw [hclm_sub, ← dualNorm_eq_toContinuousLinearMap_norm, hdual]
  simp [Matrix.toLpLin_apply]

-- Proof sketch: `is_l_smooth_on` is the derivative Lipschitz estimate from Definition 5.1, and
-- the previous norm identity reduces that estimate to the operator norm bound for `A.toLpLin p q`.
set_option maxHeartbeats 800000 in
/-- the induced matrix norm `Real.toNNReal ‖A‖[p,q]` is a global
smoothness parameter for the quadratic-affine function on `WithLp p (ι → ℝ)`. -/
theorem quadratic_affine_function_on_lp_is_l_smooth_on_opNorm
    (p q : ENNReal) [DecidableEq ι] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate p q]
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) (b : (ι → ℝ)) (c : ℝ) :
    is_l_smooth_on (quadratic_affine_function_on_lp p A b c) Set.univ
      (Real.toNNReal ‖A‖[p,q]) := by
  rw [is_l_smooth_on_iff]
  refine ⟨?_, ?_⟩
  · intro x hx
    -- Differentiability is immediate from the explicit `HasFDerivAt` formula.
    exact (quadratic_affine_function_on_lp_hasFDerivAt p A hA b c x).differentiableAt
  · intro x hx y hy
    -- The derivative-difference formula matches the source proof's `‖A (x - y)‖` estimate.
    rw [quadratic_affine_function_on_lp_fderiv_sub_norm_eq p q A hA b c x y]
    have hOp :
        ‖A.toLpLin p q‖ = (Real.toNNReal ‖A‖[p,q] : ℝ) := by
      rw [Real.toNNReal_of_nonneg (norm_nonneg ((A.toLpLin p q).toContinuousLinearMap))]
      rfl
    calc
      ‖A.toLpLin p q (x - y)‖ ≤ ‖A.toLpLin p q‖ * ‖x - y‖ := by
        convert! (A.toLpLin p q).toContinuousLinearMap.le_opNorm (x - y) using 1 <;> rfl
      _ = (Real.toNNReal ‖A‖[p,q] : ℝ) * ‖x - y‖ := by
        rw [hOp]
-- Proof sketch: evaluate any smoothness inequality on a unit-ball maximizer of `A.toLpLin p q`;
-- the derivative-difference identity then forces every valid smoothness constant to dominate
-- `‖A‖[p,q]`.
/-- every global smoothness parameter of the quadratic-affine function
dominates `Real.toNNReal ‖A‖[p,q]`. -/
private theorem quadratic_affine_function_on_lp_opNorm_le_of_is_l_smooth_on
    (p q : ENNReal) [DecidableEq ι] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate p q]
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) (b : (ι → ℝ)) (c : ℝ) {L : NNReal}
    (hL : is_l_smooth_on (quadratic_affine_function_on_lp p A b c) Set.univ L) :
    Real.toNNReal ‖A‖[p,q] ≤ L := by
  -- Local instance justification (proof-local temporary data): norm attainment uses finite-dimensionality of the transported WithLp space.
  letI : FiniteDimensional ℝ (WithLp p (ι → ℝ)) :=
    (PiLp.continuousLinearEquiv p ℝ (fun _ : ι ↦ ℝ)).toLinearEquiv.symm.finiteDimensional
  obtain ⟨xStar, hxStar_unit, hxStar_value⟩ := LinearMap.exists_norm_le_one_eq_norm (A.toLpLin p q)
  rw [is_l_smooth_on_iff] at hL
  have hbound := hL.2 xStar (by simp) 0 (by simp)
  have hbound' := hbound
  rw [quadratic_affine_function_on_lp_fderiv_sub_norm_eq p q A hA b c] at hbound'
  have hnorm_le : ‖A‖[p,q] ≤ (L : ℝ) := by
    calc
      ‖A‖[p,q] = ‖A.toLpLin p q xStar‖ := by
        simpa using hxStar_value
      _ ≤ (L : ℝ) * ‖xStar‖ := by
        simpa using hbound'
      _ ≤ (L : ℝ) * 1 := by
        exact mul_le_mul_of_nonneg_left hxStar_unit L.2
      _ = L := by
        simp
  change (Real.toNNReal ‖A‖[p,q] : ℝ) ≤ (L : ℝ)
  rw [Real.toNNReal_of_nonneg (norm_nonneg ((A.toLpLin p q).toContinuousLinearMap))]
  exact hnorm_le

-- Proof sketch: differentiate `quadratic_affine_function_on_lp p A b c` on the `WithLp` model;
-- the symmetry hypothesis identifies the derivative difference with the operator `A.toLpLin p q`,
-- which yields `is_l_smooth_on` with parameter `Real.toNNReal ‖A‖[p,q]`.
-- For optimality, use the unit-ball maximizer for the induced operator norm to show that any
-- smoothness constant must dominate this operator norm.
/-- For a symmetric matrix, the smallest global smoothness parameter of the quadratic-affine function on `WithLp p (ι → ℝ)` is `Real.toNNReal ‖A‖[p,q]` for Hölder-conjugate exponents `p` and `q`. -/
theorem quadratic_affine_function_on_lp_opNorm_isLeast_smoothness_parameter
    (p q : ENNReal) [DecidableEq ι] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate p q]
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) (b : (ι → ℝ)) (c : ℝ) :
    IsLeast
      {L : NNReal | is_l_smooth_on (quadratic_affine_function_on_lp p A b c) Set.univ L}
      (Real.toNNReal ‖A‖[p,q]) := by
  refine ⟨quadratic_affine_function_on_lp_is_l_smooth_on_opNorm p q A hA b c, ?_⟩
  intro L hL
  -- The upper-bound helper gives existence, and the norm-attainment helper gives optimality.
  exact quadratic_affine_function_on_lp_opNorm_le_of_is_l_smooth_on p q A hA b c hL

end

section

variable {ι : Type*} [Fintype ι]

/-- The quadratic objective `x ↦ (1 / 2) * xᵀ G x + bᵀ x + c`, with Hessian `G`
when `G` is symmetric. -/
abbrev quadraticObjective (G : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (c : ℝ) : EuclideanSpace ℝ ι → ℝ :=
  let evaluate := quadratic_affine_function_on_lp 2 G b.ofLp c
  fun x ↦ evaluate x

variable [DecidableEq ι]

/-- Evaluating `quadraticObjective G b c` means substituting `x` into the explicit quadratic
formula `1 / 2 * xᵀ G x + bᵀ x + c`. -/
theorem quadraticObjective_apply (G : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ)
    (x : EuclideanSpace ℝ ι) :
    quadraticObjective G b c x =
      (1 / 2 : ℝ) * dotProduct x (Matrix.toEuclideanLin G x) + dotProduct b x + c :=
  rfl

/-- For a symmetric matrix `G`, the half-scaled Euclidean quadratic form has
Fréchet derivative at `x` given by the Riesz functional of `G.toEuclideanLin x`. -/
theorem Matrix.hasFDerivAt_half_inner_toEuclideanLin
    (G : Matrix ι ι ℝ) (hG : G.IsSymm) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * inner ℝ (G.toEuclideanLin y) y)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (Matrix.toEuclideanLin G x)) x := by
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G)
  have hHermitian : G.IsHermitian := by
    simpa [Matrix.isHermitian_iff_isSymm] using hG
  have hSymmLin' : (Matrix.toEuclideanLin G).IsSymmetric := by
    exact (Matrix.isSymmetric_toEuclideanLin_iff (A := G)).2 hHermitian
  have hSymmLin : (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).IsSymmetric := by
    simpa [T] using hSymmLin'
  have hCore :
      HasStrictFDerivAt (fun y : EuclideanSpace ℝ ι ↦ T.reApplyInnerSelf y) (2 • innerSL ℝ (T x)) x :=
    hSymmLin.hasStrictFDerivAt_reApplyInnerSelf x
  have hScaled :
      HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * T.reApplyInnerSelf y)
        ((1 / 2 : ℝ) • (2 • innerSL ℝ (T x))) x :=
    hCore.hasFDerivAt.const_mul (1 / 2 : ℝ)
  have hFun :
      (fun y : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * T.reApplyInnerSelf y) =
        (fun y : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * inner ℝ (G.toEuclideanLin y) y) := by
    funext y
    rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    simp [T]
  have hDeriv :
      ((1 / 2 : ℝ) • (2 • innerSL ℝ (T x))) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (Matrix.toEuclideanLin G x) := by
    ext y
    simp [T, InnerProductSpace.toDual_apply_apply]
  rw [hFun, hDeriv] at hScaled
  exact hScaled

/-- A symmetric quadratic objective has gradient `G x + b`. -/
theorem hasGradientAt_quadraticObjective
    (G : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ)
    (hG : G.IsSymm) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (quadraticObjective G b c) (Matrix.toEuclideanLin G x + b) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hQuadratic :
      HasFDerivAt
        (fun y : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * dotProduct y (G.toEuclideanLin y))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (G.toEuclideanLin x)) x := by
    simpa only [real_inner_comm _ (G.toEuclideanLin _),
      Matrix.inner_toEuclideanLin_eq_dotProduct_mulVec, Matrix.ofLp_toLpLin,
      Matrix.toLin'_apply] using
      G.hasFDerivAt_half_inner_toEuclideanLin hG x
  have hLinear :
      HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ dotProduct b y)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) b) x := by
    -- The affine term is already a continuous linear functional.
    convert (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) b).hasFDerivAt (x := x) using 1
    ext y
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
  -- Add the quadratic core, the linear term, and the constant term.
  have hFun :
      quadraticObjective G b c =
        (fun y : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * dotProduct y (Matrix.toEuclideanLin G y)) +
          ((fun y : EuclideanSpace ℝ ι ↦ dotProduct b y) + fun _ : EuclideanSpace ℝ ι ↦ c) := by
    funext y
    simp [quadraticObjective_apply, add_assoc]
  have hDeriv :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (Matrix.toEuclideanLin G x + b) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (Matrix.toEuclideanLin G x) +
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) b + 0) := by
    ext y
    simp [InnerProductSpace.toDual_apply_apply, add_assoc, add_left_comm, add_comm]
  rw [hFun, hDeriv]
  exact hQuadratic.add (hLinear.add (hasFDerivAt_const c x))

/-- The gradient of a symmetric quadratic objective is `G x + b`. -/
theorem gradient_quadraticObjective
    (G : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ)
    (hG : G.IsSymm) (x : EuclideanSpace ℝ ι) :
    gradient (quadraticObjective G b c) x = Matrix.toEuclideanLin G x + b :=
  (hasGradientAt_quadraticObjective G b c hG x).gradient

/-- The Fréchet derivative of a symmetric quadratic objective at `x` is the Riesz
functional represented by `b + G.toEuclideanLin x`. -/
theorem Matrix.fderiv_quadraticObjective
    (G : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ)
    (hG : G.IsSymm) (x : EuclideanSpace ℝ ι) :
    fderiv ℝ (quadraticObjective G b c) x =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (b + G.toEuclideanLin x) := by
  simpa only [add_comm (G.toEuclideanLin x) b] using
    (hasGradientAt_quadraticObjective G b c hG x).hasFDerivAt.fderiv

/-- If `G` is symmetric, the Hessian at every base point acts on a direction `s`
as `G.toEuclideanLin s`. -/
theorem Matrix.hessian_quadraticObjective_apply
    (G : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ)
    (hG : G.IsSymm) (x s : EuclideanSpace ℝ ι) :
    hessian (quadraticObjective G b c) x s = G.toEuclideanLin s := by
  have hgrad : gradient (quadraticObjective G b c) =
      fun y ↦ G.toEuclideanLin y + b :=
    funext (gradient_quadraticObjective G b c hG)
  let L := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) G
  have hderiv : HasFDerivAt (fun y ↦ G.toEuclideanLin y + b) L x :=
    L.hasFDerivAt.add_const b
  rw [hessian_def, hgrad, hderiv.fderiv]
  rfl

/-- For symmetric `G`, expanding the quadratic objective at a reference point
splits the value at `x + s` into the old value, the gradient pairing, and the quadratic
remainder `1 / 2 * sᵀ G s`. -/
theorem quadraticObjective_eq_at_reference_add_gradient_displacement
    (G : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ)
    (hG : G.IsSymm) (x s : EuclideanSpace ℝ ι) :
    quadraticObjective G b c (x + s) =
      quadraticObjective G b c x +
        dotProduct ((gradient (quadraticObjective G b c) x : EuclideanSpace ℝ ι)) s +
        (1 / 2 : ℝ) * dotProduct s (G.mulVec s) := by
  have hcross : dotProduct x (G.mulVec s) = dotProduct s (G.mulVec x) := by
    -- Symmetry lets us identify the two mixed terms in the quadratic expansion.
    simpa [hG.eq] using Matrix.dotProduct_transpose_mulVec G x s
  -- Expand `f (x + s)` directly and collapse the symmetric cross terms.
  rw [quadraticObjective_apply, quadraticObjective_apply, gradient_quadraticObjective G b c hG x]
  simp [dotProduct_add, dotProduct_comm, add_assoc, add_left_comm, add_comm, mul_add, add_mul,
    hcross]
  ring

/-- The total inverse candidate for the affine quadratic with linear coefficient `b`
and matrix `G` is `-(G⁻¹).toEuclideanLin b`. -/
def Matrix.quadraticMinimizer (G : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  -(G⁻¹).toEuclideanLin b

/-- For a positive-definite matrix `G`, the inverse candidate solves the stationary
equation `b + G x = 0`. -/
theorem Matrix.quadraticMinimizer_stationary
    (G : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (hG : G.PosDef) :
    b + G.toEuclideanLin (G.quadraticMinimizer b) = 0 := by
  have hdet : IsUnit G.det := isUnit_iff_ne_zero.mpr (ne_of_gt hG.det_pos)
  rw [Matrix.quadraticMinimizer, map_neg, Matrix.toEuclideanLin_mul_apply,
    Matrix.mul_nonsing_inv G hdet]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]

/-- Translating a symmetric quadratic objective from a stationary point adds just
the half-scaled quadratic form of the displacement. -/
theorem Matrix.quadraticObjective_add_of_stationary
    (G : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ)
    {x s : EuclideanSpace ℝ ι} (hG : G.IsSymm) (hx : b + G.toEuclideanLin x = 0) :
    quadraticObjective G b c (x + s) =
      quadraticObjective G b c x + (1 / 2 : ℝ) * inner ℝ (G.toEuclideanLin s) s := by
  rw [quadraticObjective_eq_at_reference_add_gradient_displacement G b c hG,
    gradient_quadraticObjective G b c hG, add_comm (G.toEuclideanLin x) b, hx,
    real_inner_comm s (G.toEuclideanLin s), Matrix.inner_toEuclideanLin_eq_dotProduct_mulVec]
  simp

/-- If `G` is positive definite, its affine quadratic objective is strictly convex
on the whole Euclidean space. -/
theorem Matrix.strictConvexOn_quadraticObjective_of_posDef
    (G : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ) (hG : G.PosDef) :
    StrictConvexOn ℝ Set.univ (quadraticObjective G b c) := by
  have hsymm : G.IsSymm := by simpa only [Matrix.isHermitian_iff_isSymm] using hG.isHermitian
  rw [strictConvexOn_iff_inner_gradient_sub_pos _ convex_univ
    (fun x _ ↦ (hasGradientAt_quadraticObjective G b c hsymm x).differentiableAt)]
  intro x y _ _ hxy
  rw [gradient_quadraticObjective G b c hsymm x, gradient_quadraticObjective G b c hsymm y,
    add_sub_add_right_eq_sub, ← map_sub]
  exact hG.inner_toEuclideanLin_self_pos (sub_ne_zero.mpr hxy)

/-- A positive-definite affine quadratic objective attains its global minimum at
the inverse candidate `G.quadraticMinimizer b`. -/
theorem Matrix.isMinOn_quadraticObjective_of_posDef
    (G : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ) (hG : G.PosDef) :
    IsMinOn (quadraticObjective G b c) Set.univ (G.quadraticMinimizer b) := by
  have hsymm : G.IsSymm := by simpa only [Matrix.isHermitian_iff_isSymm] using hG.isHermitian
  intro x _
  let x₀ := G.quadraticMinimizer b
  change quadraticObjective G b c x₀ ≤ quadraticObjective G b c x
  have htr := G.quadraticObjective_add_of_stationary b c (x := x₀) (s := x - x₀)
    hsymm (G.quadraticMinimizer_stationary b hG)
  have hshift : x₀ + (x - x₀) = x := by abel
  rw [hshift] at htr
  rw [htr]
  exact le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (G.inner_toEuclideanLin_nonneg_of_posSemidef hG.posSemidef _))

/-- Every global minimizer of a positive-definite affine quadratic objective equals
the inverse candidate. -/
theorem Matrix.eq_quadraticMinimizer_of_isMinOn_of_posDef
    (G : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (c : ℝ) (hG : G.PosDef)
    {x : EuclideanSpace ℝ ι} (hx : IsMinOn (quadraticObjective G b c) Set.univ x) :
    x = G.quadraticMinimizer b := by
  have hsymm : G.IsSymm := by simpa only [Matrix.isHermitian_iff_isSymm] using hG.isHermitian
  let x₀ := G.quadraticMinimizer b
  change x = x₀
  have heq : quadraticObjective G b c x = quadraticObjective G b c x₀ :=
    le_antisymm (hx (Set.mem_univ x₀))
      (G.isMinOn_quadraticObjective_of_posDef b c hG (Set.mem_univ x))
  have htr := G.quadraticObjective_add_of_stationary b c (x := x₀) (s := x - x₀)
    hsymm (G.quadraticMinimizer_stationary b hG)
  have hshift : x₀ + (x - x₀) = x := by abel
  rw [hshift, heq] at htr
  by_contra hne
  have hpos := hG.inner_toEuclideanLin_self_pos (sub_ne_zero.mpr hne)
  linarith

end

end

/-- Expansion of the quadratic form on a linear combination. -/
public lemma Matrix.dotProduct_mulVec_combo {ι : Type*} [Fintype ι] {Q : Matrix (ι) (ι) ℝ}
    (x y : ι → ℝ) (t u : ℝ) :
    dotProduct (t • x + u • y) (Q.mulVec (t • x + u • y)) =
      t ^ 2 * dotProduct x (Q.mulVec x) + u ^ 2 * dotProduct y (Q.mulVec y) +
        t * u * (dotProduct x (Q.mulVec y) + dotProduct y (Q.mulVec x)) := by
  simp [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, pow_two]
  ring

/-- Quadratic form of a difference expressed via cross terms. -/
public lemma Matrix.dotProduct_mulVec_sub_self {ι : Type*} [Fintype ι] {Q : Matrix (ι) (ι) ℝ}
    (x y : ι → ℝ) :
    dotProduct (x - y) (Q.mulVec (x - y)) =
      dotProduct x (Q.mulVec x) + dotProduct y (Q.mulVec y) -
        (dotProduct x (Q.mulVec y) + dotProduct y (Q.mulVec x)) := by
  simpa [sub_eq_add_neg, pow_two, neg_smul] using
    (Matrix.dotProduct_mulVec_combo (Q := Q) x y (1 : ℝ) (-1 : ℝ))
