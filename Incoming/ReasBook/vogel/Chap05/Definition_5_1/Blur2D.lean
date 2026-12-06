/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.Blur.Discrete
public import ReasLib.Probability.Distributions.PoissonGaussian

/-!
# Planar image blur and pixel observations

Continuous planar blur integrates a four-variable point spread function against the input image.
Pixel energy integrates the image against planar volume restricted to the pixel region.

Sampling the kernel on a grid gives the discrete blur weights. Midpoint coordinates give
midpoint quadrature, and an explicit error array gives the noisy observation. The single-pixel
noise law convolves a real-valued Poisson count with a centered Gaussian.
-/

open MeasureTheory
open scoped BigOperators Convolution NNReal

/- vogel | Chap05.Definition_5_1 | ComputationalMethodsInverseProblems_Vogel_2002.Chap05.Definition_5_1.Blur2D -/
#check (_root_.Blur2D.operator : ∀
    (k : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (f : (ℝ × ℝ) → ℝ), (ℝ × ℝ) → ℝ)

#check (_root_.Blur2D.operator_apply : ∀
    (k : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (f : (ℝ × ℝ) → ℝ)
    (p : ℝ × ℝ),
    _root_.Blur2D.operator k f p = ∫ q : ℝ × ℝ, k p q * f q)

#check (_root_.Blur2D.pixelEnergy : ∀ (Ω : Set (ℝ × ℝ)) (g : (ℝ × ℝ) → ℝ), ℝ)

#check (_root_.Blur2D.pixelEnergy_def : ∀ (Ω : Set (ℝ × ℝ)) (g : (ℝ × ℝ) → ℝ),
    _root_.Blur2D.pixelEnergy Ω g = ∫ p in Ω, g p)

#check (_root_.Blur2D.pixelNoiseLaw : ∀ (gij σ2 : ℝ≥0), Measure ℝ)

#check (_root_.Blur2D.pixelNoiseLaw_def : ∀ (gij σ2 : ℝ≥0),
    _root_.Blur2D.pixelNoiseLaw gij σ2 =
      (ProbabilityTheory.poissonMeasure gij).map (Nat.cast : ℕ → ℝ) ∗
        ProbabilityTheory.gaussianReal 0 σ2)

#check (@_root_.Blur2D.sampledPSF : ∀ {n_x n_y : ℕ}
    (k : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (Δx Δy : ℝ)
    (xcoord : Fin n_x → ℝ)
    (ycoord : Fin n_y → ℝ),
    Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)

#check (@_root_.Blur2D.sampledPSF_apply : ∀ {n_x n_y : ℕ}
    (k : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (Δx Δy : ℝ)
    (xcoord : Fin n_x → ℝ)
    (ycoord : Fin n_y → ℝ)
    (i μ : Fin n_x)
    (j ν : Fin n_y),
    _root_.Blur2D.sampledPSF k Δx Δy xcoord ycoord i μ j ν =
      k (xcoord i, ycoord j) (xcoord μ, ycoord ν) * Δx * Δy)

#check (@_root_.Blur2D.discreteBlur : ∀ {n_x n_y : ℕ}
    (t : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (f : Matrix (Fin n_x) (Fin n_y) ℝ), Matrix (Fin n_x) (Fin n_y) ℝ)

#check (@_root_.Blur2D.discreteBlur_apply : ∀ {n_x n_y : ℕ}
    (t : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (f : Matrix (Fin n_x) (Fin n_y) ℝ)
    (i : Fin n_x)
    (j : Fin n_y),
    _root_.Blur2D.discreteBlur t f i j = ∑ μ, ∑ ν, t i μ j ν * f μ ν)

#check (@_root_.Blur2D.observedImage : ∀ {n_x n_y : ℕ}
    (t : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (f η : Matrix (Fin n_x) (Fin n_y) ℝ), Matrix (Fin n_x) (Fin n_y) ℝ)

#check (@_root_.Blur2D.observedImage_apply : ∀ {n_x n_y : ℕ}
    (t : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (f η : Matrix (Fin n_x) (Fin n_y) ℝ)
    (i : Fin n_x)
    (j : Fin n_y),
    _root_.Blur2D.observedImage t f η i j = _root_.Blur2D.discreteBlur t f i j + η i j)

#check (@_root_.Blur2D.sampledObservedImage : ∀ {n_x n_y : ℕ}
    (k : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (Δx Δy : ℝ)
    (xcoord : Fin n_x → ℝ)
    (ycoord : Fin n_y → ℝ)
    (f η : Matrix (Fin n_x) (Fin n_y) ℝ), Matrix (Fin n_x) (Fin n_y) ℝ)

#check (_root_.Blur2D.translationInvariantKernel : ∀ (κ : (ℝ × ℝ) → ℝ),
    (ℝ × ℝ) → (ℝ × ℝ) → ℝ)

#check (_root_.Blur2D.translationInvariantKernel_apply : ∀ (κ : (ℝ × ℝ) → ℝ) (p q : ℝ × ℝ),
    _root_.Blur2D.translationInvariantKernel κ p q = κ (p - q))

#check (_root_.Blur2D.operator_eq_convolution : ∀ (κ f : (ℝ × ℝ) → ℝ),
    _root_.Blur2D.operator (_root_.Blur2D.translationInvariantKernel κ) f =
      MeasureTheory.convolution f κ (ContinuousLinearMap.mul ℝ ℝ) MeasureSpace.volume)

#check (_root_.Blur2D.translationInvariantDiscretePSF : ∀ (κ : (ℝ × ℝ) → ℝ) (Δx Δy : ℝ),
    ℤ → ℤ → ℝ)

#check (_root_.Blur2D.translationInvariantDiscretePSF_apply : ∀
    (κ : (ℝ × ℝ) → ℝ) (Δx Δy : ℝ) (i j : ℤ),
    _root_.Blur2D.translationInvariantDiscretePSF κ Δx Δy i j =
      κ (((i : ℝ) * Δx), ((j : ℝ) * Δy)) * Δx * Δy)
