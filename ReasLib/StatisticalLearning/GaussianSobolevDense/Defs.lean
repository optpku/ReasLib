/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import ReasLib.Analysis.Calculus.RadialCutoff
import ReasLib.Analysis.Convolution.ProductMollifier
import ReasLib.StatisticalLearning.GaussianMeasure

/-!
# Strong Gaussian Sobolev Space Definitions

For an arbitrary measure on Euclidean space, `GaussianSobolevNormSq` is the sum of the
squared L² seminorms of a function and the operator norm of its pointwise Fréchet derivative.
`GaussianSobolevNorm` is the square root of that extended-real quantity.

`MemW12Gaussian` requires L² membership for both the function and its pointwise derivative.
The imported radial cutoffs and product mollifiers provide the operations used in density
results for smooth compactly supported approximation. The real-line definitions use the same
conventions for an arbitrary measure on ℝ.
-/

open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ContDiff ENNReal NNReal Topology

namespace GaussianSobolev

variable {n : ℕ}

/-- Abbreviation for n-dimensional Euclidean space -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Gaussian Sobolev Space -/

/-- The Gaussian Sobolev norm squared: ‖f‖_{L²(γ)}² + ‖∇f‖_{L²(γ)}² -/
noncomputable def GaussianSobolevNormSq (n : ℕ) (f : E n → ℝ)
    (γ : Measure (E n)) : ℝ≥0∞ :=
  eLpNorm f 2 γ ^ 2 + eLpNorm (fun x ↦ ‖fderiv ℝ f x‖) 2 γ ^ 2

/-- The Gaussian Sobolev norm: (‖f‖_{L²(γ)}² + ‖∇f‖_{L²(γ)}²)^{1/2} -/
noncomputable def GaussianSobolevNorm (n : ℕ) (f : E n → ℝ)
    (γ : Measure (E n)) : ℝ≥0∞ :=
  (GaussianSobolevNormSq n f γ) ^ (1/2 : ℝ)

/-- Membership in W^{1,2}(γ) means that both `f` and its pointwise Fréchet derivative
`fun x ↦ fderiv ℝ f x` satisfy `MemLp` at exponent two with respect to `γ`. -/
def MemW12Gaussian (n : ℕ) (f : E n → ℝ) (γ : Measure (E n)) : Prop :=
  MemLp f 2 γ ∧ MemLp (fun x ↦ fderiv ℝ f x) 2 γ

/-- Membership in W^{1,2}(γ) is equivalent to finiteness of the squared Sobolev norm
and almost-everywhere strong measurability of the function and its pointwise derivative. -/
lemma memW12Gaussian_iff_sobolevNormSq_lt_top {f : E n → ℝ}
    {γ : Measure (E n)} :
    MemW12Gaussian n f γ ↔
      GaussianSobolevNormSq n f γ < ⊤ ∧
      AEStronglyMeasurable f γ ∧
      AEStronglyMeasurable (fun x ↦ fderiv ℝ f x) γ := by
  constructor
  · rintro ⟨hf, hdf⟩
    refine ⟨?_, hf.aestronglyMeasurable, hdf.aestronglyMeasurable⟩
    rw [GaussianSobolevNormSq, eLpNorm_norm _ hdf.aestronglyMeasurable]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.pow_lt_top hf.eLpNorm_lt_top,
      ENNReal.pow_lt_top hdf.eLpNorm_lt_top⟩
  · rintro ⟨hsum, hf_meas, hdf_meas⟩
    rw [GaussianSobolevNormSq, eLpNorm_norm _ hdf_meas] at hsum
    have ⟨h1, h2⟩ := ENNReal.add_lt_top.mp hsum
    exact ⟨(ENNReal.pow_lt_top_iff.mp h1).resolve_right (by decide),
      (ENNReal.pow_lt_top_iff.mp h2).resolve_right (by decide)⟩

/-! ### Algebra of the squared Sobolev seminorm -/

/-- Negation preserves the squared Sobolev seminorm for any measure `γ`. -/
lemma gaussianSobolevNormSq_neg (f : E n → ℝ) (γ : Measure (E n)) :
    GaussianSobolevNormSq n (-f) γ = GaussianSobolevNormSq n f γ := by
  simp only [GaussianSobolevNormSq]
  congr 1
  · -- eLpNorm of -f equals eLpNorm of f
    have h := eLpNorm_neg f 2 γ
    exact congrArg (· ^ 2) h
  · -- For the gradient term: fderiv of -f is -fderiv f
    have h_eq : (fun x => ‖fderiv ℝ (-f) x‖) = (fun x => ‖fderiv ℝ f x‖) := by
      ext x
      rw [fderiv_neg]
      simp only [norm_neg]
    rw [h_eq]

/-- The squared Sobolev error is symmetric in the two functions for any measure `γ`. -/
lemma gaussianSobolevNormSq_sub_comm (f g : E n → ℝ) (γ : Measure (E n)) :
    GaussianSobolevNormSq n (f - g) γ = GaussianSobolevNormSq n (g - f) γ := by
  have h : f - g = -(g - f) := by
    ext x
    simp only [Pi.sub_apply, Pi.neg_apply]
    ring
  rw [h, gaussianSobolevNormSq_neg]

/-- The elementary inequality (a + b)² ≤ 2a² + 2b² for ENNReal -/
private lemma ennreal_sq_add_le (a b : ℝ≥0∞) : (a + b)^2 ≤ 2 * a^2 + 2 * b^2 := by
  by_cases ha : a = ⊤
  · simp [ha]
  by_cases hb : b = ⊤
  · simp [hb]
  -- Both finite case: lift to NNReal
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  simp only [← ENNReal.coe_add, ← ENNReal.coe_pow, ← ENNReal.coe_mul, ← ENNReal.coe_ofNat]
  rw [ENNReal.coe_le_coe]
  -- NNReal arithmetic: (a + b)² ≤ 2(a² + b²) = 2a² + 2b² by AM-GM
  calc (a + b)^2 ≤ 2 * (a^2 + b^2) := add_sq_le
    _ = 2 * a^2 + 2 * b^2 := by ring

/-- The squared L² seminorm of a sum of a.e. strongly measurable functions is at most
twice the sum of their squared L² seminorms. -/
private lemma eLpNorm_add_sq_le' (f g : E n → ℝ) (μ : Measure (E n))
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (f + g) 2 μ ^ 2 ≤ 2 * eLpNorm f 2 μ ^ 2 + 2 * eLpNorm g 2 μ ^ 2 := by
  have h2 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have htri := eLpNorm_add_le (μ := μ) (f := f) (g := g) h2
  calc eLpNorm (f + g) 2 μ ^ 2
      ≤ (eLpNorm f 2 μ + eLpNorm g 2 μ)^2 := ENNReal.pow_le_pow_left htri
    _ ≤ 2 * eLpNorm f 2 μ ^ 2 + 2 * eLpNorm g 2 μ ^ 2 := ennreal_sq_add_le _ _

/-- For a.e. strongly measurable functions with respect to `γ` that are differentiable with
continuous Fréchet derivatives, the squared Sobolev seminorm of the sum is at most twice the
sum of the squared seminorms. -/
lemma gaussianSobolevNormSq_add_le_of_diff (f g : E n → ℝ) (γ : Measure (E n))
    (hf : AEStronglyMeasurable f γ) (hg : AEStronglyMeasurable g γ)
    (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g)
    (hf_cont : Continuous (fun x => fderiv ℝ f x))
    (hg_cont : Continuous (fun x => fderiv ℝ g x)) :
    GaussianSobolevNormSq n (f + g) γ ≤
      2 * GaussianSobolevNormSq n f γ + 2 * GaussianSobolevNormSq n g γ := by
  simp only [GaussianSobolevNormSq]
  -- L² term uses the triangle inequality
  have hL2 := eLpNorm_add_sq_le' f g γ hf hg
  -- Gradient term: use that fderiv (f + g) = fderiv f + fderiv g for differentiable functions
  have hgrad_eq : ∀ x, fderiv ℝ (f + g) x = fderiv ℝ f x + fderiv ℝ g x := by
    intro x
    exact fderiv_add (hf_diff x) (hg_diff x)
  -- Therefore ||fderiv (f+g) x|| ≤ ||fderiv f x|| + ||fderiv g x||
  have hgrad_bound : ∀ x, ‖fderiv ℝ (f + g) x‖ ≤ ‖fderiv ℝ f x‖ + ‖fderiv ℝ g x‖ := by
    intro x
    rw [hgrad_eq]
    exact norm_add_le _ _
  -- Measurability of gradient norms
  have hf_norm_aesm : AEStronglyMeasurable (fun x => ‖fderiv ℝ f x‖) γ :=
    hf_cont.aestronglyMeasurable.norm
  have hg_norm_aesm : AEStronglyMeasurable (fun x => ‖fderiv ℝ g x‖) γ :=
    hg_cont.aestronglyMeasurable.norm
  -- Use monotonicity: ||grad(f+g)||_Lp ≤ ||grad f + grad g||_Lp
  have hmono : eLpNorm (fun x => ‖fderiv ℝ (f + g) x‖) 2 γ ≤
      eLpNorm (fun x => ‖fderiv ℝ f x‖ + ‖fderiv ℝ g x‖) 2 γ := by
    have hgrad_meas : AEStronglyMeasurable (fun x ↦ ‖fderiv ℝ (f + g) x‖) γ := by
      simpa only [hgrad_eq, Pi.add_apply] using (hf_cont.add hg_cont).aestronglyMeasurable.norm
    apply eLpNorm_mono_real hgrad_meas
    intro x
    simp only [Real.norm_eq_abs, abs_norm]
    exact hgrad_bound x
  -- Triangle inequality for gradient L² norms
  have h2 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hgrad_tri := eLpNorm_add_le (μ := γ)
    (f := fun x ↦ ‖fderiv ℝ f x‖) (g := fun x ↦ ‖fderiv ℝ g x‖) h2
  -- Combine bounds for gradient term
  have hgrad : eLpNorm (fun x => ‖fderiv ℝ (f + g) x‖) 2 γ ^ 2 ≤
      2 * eLpNorm (fun x => ‖fderiv ℝ f x‖) 2 γ ^ 2 +
      2 * eLpNorm (fun x => ‖fderiv ℝ g x‖) 2 γ ^ 2 := by
    calc eLpNorm (fun x => ‖fderiv ℝ (f + g) x‖) 2 γ ^ 2
        ≤ eLpNorm (fun x => ‖fderiv ℝ f x‖ + ‖fderiv ℝ g x‖) 2 γ ^ 2 :=
          ENNReal.pow_le_pow_left hmono
      _ ≤ (eLpNorm (fun x => ‖fderiv ℝ f x‖) 2 γ + eLpNorm (fun x => ‖fderiv ℝ g x‖) 2 γ)^2 :=
          ENNReal.pow_le_pow_left hgrad_tri
      _ ≤ 2 * eLpNorm (fun x => ‖fderiv ℝ f x‖) 2 γ ^ 2 +
          2 * eLpNorm (fun x => ‖fderiv ℝ g x‖) 2 γ ^ 2 := ennreal_sq_add_le _ _
  -- Combine L² and gradient bounds
  calc eLpNorm (f + g) 2 γ ^ 2 + eLpNorm (fun x => ‖fderiv ℝ (f + g) x‖) 2 γ ^ 2
      ≤ (2 * eLpNorm f 2 γ ^ 2 + 2 * eLpNorm g 2 γ ^ 2) +
        (2 * eLpNorm (fun x => ‖fderiv ℝ f x‖) 2 γ ^ 2 +
         2 * eLpNorm (fun x => ‖fderiv ℝ g x‖) 2 γ ^ 2) := add_le_add hL2 hgrad
    _ = 2 * (eLpNorm f 2 γ ^ 2 + eLpNorm (fun x => ‖fderiv ℝ f x‖) 2 γ ^ 2) +
        2 * (eLpNorm g 2 γ ^ 2 + eLpNorm (fun x => ‖fderiv ℝ g x‖) 2 γ ^ 2) := by ring

/-! ### The Space W^{1,2}(γ) -/

/-- The Gaussian Sobolev space W^{1,2}(γ) as a set -/
def W12Gaussian (n : ℕ) (γ : Measure (E n)) : Set (E n → ℝ) :=
  {f | MemW12Gaussian n f γ}

/-- Infinitely differentiable functions with compact topological support. -/
def SmoothCompactSupport (n : ℕ) : Set (E n → ℝ) :=
  {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}

end GaussianSobolev

namespace GaussianSobolevReal

/-- For a measure `γ` on ℝ, the squared Sobolev seminorm is the sum of the squared L²
seminorms of `f` and the operator norm of its pointwise Fréchet derivative. -/
noncomputable def GaussianSobolevNormSqReal (f : ℝ → ℝ) (γ : Measure ℝ) : ℝ≥0∞ :=
  eLpNorm f 2 γ ^ 2 + eLpNorm (fun x ↦ ‖fderiv ℝ f x‖) 2 γ ^ 2

/-- A real function belongs to W¹˒² with respect to `γ` when both the function and its
pointwise Fréchet derivative satisfy `MemLp` at exponent two. -/
def MemW12GaussianReal (f : ℝ → ℝ) (γ : Measure ℝ) : Prop :=
  MemLp f 2 γ ∧ MemLp (fun x ↦ fderiv ℝ f x) 2 γ

end GaussianSobolevReal
