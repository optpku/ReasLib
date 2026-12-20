/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Fourier families and real Gram matrices

`fourierFamily` multiplies a table of cyclic complex phases by coordinate
amplitudes. The real inner product of two such vectors sums the real parts of
conjugate products over the coordinates.

When conjugate phase products depend only on cyclic displacement, common real
coordinate scalings enter the inner product through their squares. The real
Gram matrix of two stacked Fourier families is positive semidefinite.
-/

@[expose] public section

open scoped BigOperators RealInnerProductSpace

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
-/

namespace Complex

/-- The real part of a complex Gram product, with the first amplitude conjugated.
The imaginary phase component is oriented for a plus-sine sum. -/
theorem gram_product_re (u a b : ℂ) :
    (u * (b * star a)).re =
      u.re * (b.re * a.re + b.im * a.im) +
        u.im * (b.re * a.im - b.im * a.re) := by
  simp [Complex.mul_re, Complex.mul_im]
  ring

end Complex

namespace ConsensusADMM.RefinedEndpoint

noncomputable section

variable {K : Type*} {N : ℕ}

/-- A cyclic phase table gives Fourier coordinates weighted by arbitrary complex amplitudes. -/
def fourierFamily (χ : K → ZMod N → ℂ) (a : K → ℂ) :
    ZMod N → EuclideanSpace ℂ K :=
  fun i ↦ WithLp.toLp 2 (fun h ↦ χ h i * a h)

/-- Coordinate `h` at phase `i` is the phase factor `χ h i` times the amplitude `a h`. -/
@[simp]
theorem fourierFamily_apply (χ : K → ZMod N → ℂ) (a : K → ℂ)
    (i : ZMod N) (h : K) : fourierFamily χ a i h = χ h i * a h := rfl

/-- The real inner product of two Fourier vectors sums the real parts of the
coordinate products, with the first argument conjugated. -/
theorem fourierFamily_inner [Fintype K] (χ : K → ZMod N → ℂ) (a b : K → ℂ)
    (i j : ZMod N) :
    inner ℝ (fourierFamily χ a i) (fourierFamily χ b j) =
      ∑ h, ((χ h j * b h) * star (χ h i * a h)).re := by
  simp only [PiLp.inner_apply, Complex.inner, fourierFamily_apply, Complex.star_def]

private theorem normalized_product_re (u v a b : ℂ) (n : ℝ) :
    (v * ((n : ℂ) * b) * star (u * ((n : ℂ) * a))).re =
      n ^ 2 * ((v * star u) * (b * star a)).re := by
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- If the phase product with the first phase conjugated depends only on cyclic displacement,
the real inner product of two Fourier vectors with common real coordinate scaling is the
displacement sum weighted by the squares of those scaling factors. -/
theorem fourierFamily_inner_weighted [Fintype K] (χ : K → ZMod N → ℂ) (n : K → ℝ)
    (a b : K → ℂ) (hphase : ∀ h i j, χ h j * star (χ h i) = χ h (j - i))
    (i j : ZMod N) :
    inner ℝ (fourierFamily χ (fun h ↦ (n h : ℂ) * a h) i)
      (fourierFamily χ (fun h ↦ (n h : ℂ) * b h) j) =
      ∑ h, n h ^ 2 * (χ h (j - i) * (b h * star (a h))).re := by
  rw [fourierFamily_inner]
  apply Finset.sum_congr rfl
  intro h _
  rw [normalized_product_re, hphase]

/-- Stacking two Fourier families produces a positive semidefinite real Gram
matrix, with the first family in block zero and the second in block one. -/
theorem fourier_gram_posSemidef [Fintype K] [NeZero N]
    (χ : K → ZMod N → ℂ) (a b : K → ℂ) :
    (Matrix.gram ℝ (fun p : Fin 2 × ZMod N ↦
      if p.1 = 0 then fourierFamily χ a p.2 else fourierFamily χ b p.2)).PosSemidef := by
  exact Matrix.posSemidef_gram ℝ _

end

end ConsensusADMM.RefinedEndpoint
