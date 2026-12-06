/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

public import ReasLib.Analysis.Calculus.Gradient.Integrability
public import ReasLib.Analysis.Distribution.AdmissiblePairing
public import ReasLib.Analysis.Distribution.BoundedVariation.Complete
public import ReasLib.Analysis.Distribution.BoundedVariation.Seminorm
public import ReasLib.MeasureTheory.Integral.EuclideanDivergence
public import ReasLib.Analysis.Distribution.TotalVariation.Smooth

/-!
# Smooth total variation in Vogel, Chapter 8

Theorem 8.16 identifies the real total variation of the L¹ class of a compactly
supported C¹ scalar on an open Euclidean domain with its derivative norm integral.
The companion checks record the gradient, divergence, and Sobolev facts used in the argument.
-/

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

open scoped ContDiff

namespace BVCompactness

/- vogel | Chap08.Theorem_8_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_16.SmoothVariation
Smooth total variation for a compactly supported C¹ scalar.
-/
#check (_root_.VariationalRegularization.totalVariation_toReal_eq_integral_norm_fderiv :
  ∀
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_smooth : ContDiff ℝ 1 φ)
    (hφ_compact : HasCompactSupport φ)
    (_ : tsupport φ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))),
    (totalVariation
        (MeasureTheory.MemLp.toLp φ
          (hφ_smooth.continuous.memLp_of_hasCompactSupport
            (μ := domainMeasure Ω) hφ_compact))).toReal =
      ∫ x, ‖fderiv ℝ φ x‖ ∂domainMeasure Ω)

/-- The real total variation of the L¹ class of a C¹ scalar compactly supported in `Ω`
equals the integral of the norm of its Fréchet derivative over `Ω`. -/
theorem smoothCompactSupport_totalVariationToReal_eq_integral_norm_fderiv
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_smooth : ContDiff ℝ 1 φ)
    (hφ_compact : HasCompactSupport φ)
    (hφ_subset : tsupport φ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    (totalVariation
        (MeasureTheory.MemLp.toLp φ
          (hφ_smooth.continuous.memLp_of_hasCompactSupport
            (μ := domainMeasure Ω) hφ_compact))).toReal =
      ∫ x, ‖fderiv ℝ φ x‖ ∂domainMeasure Ω :=
  VariationalRegularization.totalVariation_toReal_eq_integral_norm_fderiv
    hφ_smooth hφ_compact hφ_subset

#check (_root_.ContDiff.continuous_gradient (H := EuclideanSpace ℝ (Fin d)) :
  ∀ {φ : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ 1 φ → Continuous (gradient φ))

#check (_root_.HasCompactSupport.gradient (H := EuclideanSpace ℝ (Fin d)) :
  ∀ {φ : EuclideanSpace ℝ (Fin d) → ℝ}, HasCompactSupport φ → HasCompactSupport (gradient φ))

section

variable {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
  {φ : EuclideanSpace ℝ (Fin d) → ℝ}

#check (_root_.ContDiff.memLp_gradient (μ := domainMeasure Ω) :
  ∀ {φ : EuclideanSpace ℝ (Fin d) → ℝ},
    ContDiff ℝ 1 φ → HasCompactSupport φ →
      MeasureTheory.MemLp (gradient φ) 1 (domainMeasure Ω))

#check (_root_.MeasureTheory.integral_norm_gradient_eq_integral_norm_fderiv
    (μ := domainMeasure Ω) (φ := φ) :
  ∫ x, ‖gradient φ x‖ ∂domainMeasure Ω = ∫ x, ‖fderiv ℝ φ x‖ ∂domainMeasure Ω)

end

#check (_root_.EuclideanSpace.continuous_divergence_summand (d := d) :
  ∀
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (_ : ContDiff ℝ 1 φ)
    (i : Fin d),
    Continuous
      (fun x ↦
        (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) i))

#check (_root_.EuclideanSpace.continuous_divergence (d := d) :
  ∀
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (_ : ContDiff ℝ 1 φ),
    Continuous
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin d, (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) i))

#check (_root_.EuclideanSpace.divergence_eq_zero_of_notMem_tsupport (d := d) :
  ∀
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (_ : x ∉ tsupport φ),
    (∑ i : Fin d, (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) i) = 0)

section

variable (n : ℕ)

#check (_root_.EuclideanSpace.integral_divergence_eq_zero (d := n + 1) :
  ∀
    (φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (_ : ContDiff ℝ 1 φ)
    (_ : HasCompactSupport φ),
    ∫ x,
        (∑ i : Fin (n + 1), fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) i)
        ∂(MeasureTheory.volume) = 0)

end

#check (_root_.EuclideanSpace.integral_divergence_eq_zero (d := d) :
  ∀
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (_ : ContDiff ℝ 1 ψ)
    (_ : HasCompactSupport ψ),
    ∫ x,
        (∑ i : Fin d, fderiv ℝ ψ x (EuclideanSpace.single i (1 : ℝ)) i)
        ∂MeasureTheory.volume = 0)

#check (_root_.VariationalRegularization.W11.exists_of_contDiff_hasCompactSupport (d := d) :
  ∀
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_smooth : ContDiff ℝ 1 φ)
    (hφ_compact : HasCompactSupport φ)
    (_ : tsupport φ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))),
    ∃ w : W¹,¹(Ω),
      w.toL1 =
        MeasureTheory.MemLp.toLp φ
          (hφ_smooth.continuous.memLp_of_hasCompactSupport (μ := domainMeasure Ω) hφ_compact) ∧
      ∫ x, ‖w.weakGradient x‖ ∂domainMeasure Ω =
        ∫ x, ‖fderiv ℝ φ x‖ ∂domainMeasure Ω)

#check (_root_.VariationalRegularization.integral_norm_fderiv_le_of_totalVariation_toReal_le (d := d) :
  ∀
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {B : ℝ}
    (hφ_smooth : ContDiff ℝ 1 φ)
    (hφ_compact : HasCompactSupport φ)
    (_ : tsupport φ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (_ :
      (totalVariation
          (MeasureTheory.MemLp.toLp φ
            (hφ_smooth.continuous.memLp_of_hasCompactSupport
              (μ := domainMeasure Ω) hφ_compact))).toReal ≤ B),
    ∫ x, ‖fderiv ℝ φ x‖ ∂domainMeasure Ω ≤ B)

end BVCompactness
end VariationalRegularization
