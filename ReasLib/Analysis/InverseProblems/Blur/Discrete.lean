/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Vec
public import ReasLib.Analysis.InverseProblems.Blur
import Mathlib.Tactic.Ring

/-!
# Discrete planar image blur

Sampling a point spread kernel at pairs of grid points and multiplying by
the cell area gives a four-index kernel. Discrete blur sums its weighted
input pixels, and an observed image adds a noise array to that result.
Indexing image vectors by pixel pairs represents the same blur by matrix
multiplication.

For a translation-invariant kernel on a midpoint grid, the sampled weights
depend only on the signed output-minus-input pixel offsets.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 5.
-/

public section

open scoped BigOperators

noncomputable section

namespace Blur2D

/-- The four-index discrete point spread function obtained by sampling `k` at pairs of grid
points and weighting by the two spacings. Choosing midpoint coordinates gives midpoint quadrature. -/
@[expose] def sampledPSF {n_x n_y : ℕ}
    (k : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (Δx Δy : ℝ)
    (xcoord : Fin n_x → ℝ)
    (ycoord : Fin n_y → ℝ) :
    Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ :=
  fun i μ j ν ↦ k (xcoord i, ycoord j) (xcoord μ, ycoord ν) * Δx * Δy

/-- Each sampled entry evaluates `k` at the output point `(i, j)` and input point `(μ, ν)`
in grid coordinates and multiplies by the two spacings. -/
theorem sampledPSF_apply {n_x n_y : ℕ}
    (k : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (Δx Δy : ℝ)
    (xcoord : Fin n_x → ℝ)
    (ycoord : Fin n_y → ℝ)
    (i μ : Fin n_x)
    (j ν : Fin n_y) :
    sampledPSF k Δx Δy xcoord ycoord i μ j ν =
      k (xcoord i, ycoord j) (xcoord μ, ycoord ν) * Δx * Δy := rfl

/-- The deterministic discrete blur associated with a four-index discrete point spread function. -/
@[expose] def discreteBlur {n_x n_y : ℕ}
    (t : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (f : Matrix (Fin n_x) (Fin n_y) ℝ) : Matrix (Fin n_x) (Fin n_y) ℝ :=
  fun i j ↦ ∑ μ, ∑ ν, t i μ j ν * f μ ν

/-- Each discrete blur entry sums the kernel-weighted image values over both input indices. -/
theorem discreteBlur_apply {n_x n_y : ℕ}
    (t : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (f : Matrix (Fin n_x) (Fin n_y) ℝ)
    (i : Fin n_x)
    (j : Fin n_y) :
    discreteBlur t f i j = ∑ μ, ∑ ν, t i μ j ν * f μ ν := rfl

/-- The vectorization of a discrete image, with each coordinate indexed by a
pair consisting of a row index followed by a column index. -/
@[expose] def vectorize {n_x n_y : ℕ}
    (f : Matrix (Fin n_x) (Fin n_y) ℝ) : EuclideanSpace ℝ (Fin n_x × Fin n_y) :=
  WithLp.toLp 2 (Matrix.vec (Matrix.transpose f))

/-- The matrix of a four-index discrete blur kernel on vectorized images.
Its row is indexed by the output pixel and its column by the input pixel. -/
@[expose] def blurMatrix {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ) :
    Matrix (Fin n_x × Fin n_y) (Fin n_x × Fin n_y) ℝ :=
  fun p q ↦ psf p.1 q.1 p.2 q.2

/-- Applying the discrete blur matrix to a vectorized image gives the
vectorization of the discrete blur. -/
theorem blurMatrix_apply_vectorize {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (f : Matrix (Fin n_x) (Fin n_y) ℝ) :
    (blurMatrix psf).toEuclideanLin (vectorize f) =
      vectorize (discreteBlur psf f) := by
  apply WithLp.ofLp_injective
  rw [Matrix.ofLp_toLpLin]
  funext p
  rcases p with ⟨i, j⟩
  -- Unfold the vectorized matrix action and reindex the sum over pairs as nested sums.
  change Matrix.mulVec (blurMatrix psf)
      (fun p : Fin n_x × Fin n_y ↦ f p.1 p.2) (i, j) = discreteBlur psf f i j
  rw [discreteBlur_apply]
  change (∑ x : Fin n_x × Fin n_y, psf i x.1 j x.2 * f x.1 x.2) = _
  rw [← Finset.univ_product_univ, Finset.sum_product]

/-- The noisy discrete image obtained by adding an explicit error array to the discrete blur. -/
@[expose] def observedImage {n_x n_y : ℕ}
    (t : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (f η : Matrix (Fin n_x) (Fin n_y) ℝ) : Matrix (Fin n_x) (Fin n_y) ℝ :=
  fun i j ↦ discreteBlur t f i j + η i j

/-- Each observed entry is the corresponding discrete blur entry plus the error entry. -/
theorem observedImage_apply {n_x n_y : ℕ}
    (t : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (f η : Matrix (Fin n_x) (Fin n_y) ℝ)
    (i : Fin n_x)
    (j : Fin n_y) :
    observedImage t f η i j = discreteBlur t f i j + η i j := rfl

/-- The sampled noisy datum obtained by discretizing the point spread function at the given grid
coordinates and adding an explicit noise image. Midpoint coordinates give midpoint quadrature. -/
@[expose] def sampledObservedImage {n_x n_y : ℕ}
    (k : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (Δx Δy : ℝ)
    (xcoord : Fin n_x → ℝ)
    (ycoord : Fin n_y → ℝ)
    (f η : Matrix (Fin n_x) (Fin n_y) ℝ) : Matrix (Fin n_x) (Fin n_y) ℝ :=
  observedImage (sampledPSF k Δx Δy xcoord ycoord) f η

/-- The offset-indexed discrete point spread function for a translation-invariant blur model. -/
@[expose] def translationInvariantDiscretePSF
    (κ : (ℝ × ℝ) → ℝ)
    (Δx Δy : ℝ) : ℤ → ℤ → ℝ :=
  fun i j ↦ κ (((i : ℝ) * Δx), ((j : ℝ) * Δy)) * Δx * Δy

/-- The discrete point spread entry samples `κ` at the scaled signed offsets and multiplies
by the two grid spacings. -/
theorem translationInvariantDiscretePSF_apply
    (κ : (ℝ × ℝ) → ℝ)
    (Δx Δy : ℝ)
    (i j : ℤ) :
    translationInvariantDiscretePSF κ Δx Δy i j =
      κ (((i : ℝ) * Δx), ((j : ℝ) * Δy)) * Δx * Δy := rfl

/-- Midpoint sampling of a translation-invariant blur kernel depends only on the
signed output-minus-input index differences, so the sampled four-index PSF reduces to
`translationInvariantDiscretePSF`. -/
theorem sampledPSF_midpoint_eq_discretePSF
    (κ : (ℝ × ℝ) → ℝ)
    (Δx Δy : ℝ)
    {n_x n_y : ℕ}
    (i μ : Fin n_x)
    (j ν : Fin n_y) :
    sampledPSF (translationInvariantKernel κ) Δx Δy
        (fun a ↦ ((((a : ℕ) : ℝ) + (1 / 2 : ℝ)) * Δx))
        (fun b ↦ ((((b : ℕ) : ℝ) + (1 / 2 : ℝ)) * Δy))
        i μ j ν =
      translationInvariantDiscretePSF κ Δx Δy
        (((i : ℕ) : ℤ) - ((μ : ℕ) : ℤ))
        (((j : ℕ) : ℤ) - ((ν : ℕ) : ℤ)) := by
  have hx :
      ((((i : ℕ) : ℝ) + (1 / 2 : ℝ)) * Δx) - ((((μ : ℕ) : ℝ) + (1 / 2 : ℝ)) * Δx) =
        (((((i : ℕ) : ℤ) - ((μ : ℕ) : ℤ) : ℤ) : ℝ) * Δx) := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    ring
  have hy :
      ((((j : ℕ) : ℝ) + (1 / 2 : ℝ)) * Δy) - ((((ν : ℕ) : ℝ) + (1 / 2 : ℝ)) * Δy) =
        (((((j : ℕ) : ℤ) - ((ν : ℕ) : ℤ) : ℤ) : ℝ) * Δy) := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    ring
  have hpair :
      ((((i : ℕ) : ℝ) + (1 / 2 : ℝ)) * Δx, (((j : ℕ) : ℝ) + (1 / 2 : ℝ)) * Δy) -
          ((((μ : ℕ) : ℝ) + (1 / 2 : ℝ)) * Δx, (((ν : ℕ) : ℝ) + (1 / 2 : ℝ)) * Δy) =
        ((((((i : ℕ) : ℤ) - ((μ : ℕ) : ℤ) : ℤ) : ℝ) * Δx),
          (((((j : ℕ) : ℤ) - ((ν : ℕ) : ℤ) : ℤ) : ℝ) * Δy)) := by
    exact Prod.ext hx hy
  rw [sampledPSF_apply, translationInvariantKernel_apply, translationInvariantDiscretePSF_apply]
  rw [hpair]

end Blur2D
