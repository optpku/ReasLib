/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import ReasLib.Probability.Independence.Density

/-!
# Independence from Gaussian product densities

Suppose that the joint law of each finite subfamily of measurable real random
variables has a density given by the product of prescribed one-dimensional
Gaussian densities with positive variances. Then the whole family is
independent, and each coordinate has the Gaussian law with the corresponding
mean and variance. The singleton joint laws identify the marginals.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 2.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

noncomputable section

universe u v

variable {Ω : Type u} {ι : Type v} [MeasurableSpace Ω]

/-- On a singleton index set, the product Gaussian density is the
corresponding one-dimensional Gaussian density. -/
private lemma singletonGaussianProductDensity_eq_gaussianPDFReal {m σ : ι → ℝ}
    (hσ : ∀ i, 0 < σ i ^ 2) (i : ι) (x : ({i} : Finset ι) → ℝ) :
    ∏ j : ({i} : Finset ι), gaussianPDFReal (m j) ⟨σ j ^ 2, le_of_lt (hσ j)⟩ (x j) =
      gaussianPDFReal (m i) ⟨σ i ^ 2, le_of_lt (hσ i)⟩
        ((MeasurableEquiv.funUnique ({i} : Finset ι) ℝ) x) := by
  classical
  simp

/-- The product of the coordinate Gaussian densities on a finite index set,
viewed as an `NNReal`-valued function. -/
private def gaussianProductDensity {m σ : ι → ℝ} (hσ : ∀ i, 0 < σ i ^ 2)
    (J : Finset ι) (x : J → ℝ) : NNReal :=
  ⟨∏ j : J, gaussianPDFReal (m j) ⟨σ j ^ 2, le_of_lt (hσ j)⟩ (x j),
    Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _⟩

/-- The finite-dimensional Gaussian product density is continuous as an
`NNReal`-valued function. -/
private lemma jointGaussianDensityContinuous {m σ : ι → ℝ} (hσ : ∀ i, 0 < σ i ^ 2)
    (J : Finset ι) :
    Continuous (gaussianProductDensity (m := m) (σ := σ) hσ J) := by
  -- Wrap the real-valued product density once after proving continuity of the real product.
  have hcontinuous (μ : ℝ) (v : ℝ≥0) : Continuous (gaussianPDFReal μ v) := by
    rw [gaussianPDFReal_def]
    fun_prop
  refine Continuous.subtype_mk
    (by
      refine continuous_finsetProd _ fun j _ ↦ ?_
      exact (hcontinuous (m j) ⟨σ j ^ 2, le_of_lt (hσ j)⟩).comp (continuous_apply j))
    (fun x ↦ Finset.prod_nonneg fun j _ ↦ gaussianPDFReal_nonneg _ _ _)

/-- A joint law with density given by the real product of Gaussian densities also has
density given by the coercion of the corresponding nonnegative product. -/
private lemma jointLaw_eq_withDensity_gaussianProductDensity {P : Measure Ω} {X : ι → Ω → ℝ}
    {m σ : ι → ℝ} (hσ : ∀ i, 0 < σ i ^ 2)
    (h_density :
      ∀ J : Finset ι,
        P.map (fun ω ↦ J.restrict (X · ω)) =
          volume.withDensity
            (fun x : J → ℝ ↦
              ENNReal.ofReal
                (∏ j : J, gaussianPDFReal (m j) ⟨σ j ^ 2, le_of_lt (hσ j)⟩ (x j)))) :
    ∀ J : Finset ι,
      P.map (fun ω ↦ J.restrict (X · ω)) =
        volume.withDensity
          (fun x ↦ (gaussianProductDensity (m := m) (σ := σ) hσ J x : ENNReal)) := by
  intro J
  -- Repackage the real-valued density as the corresponding `NNReal`-valued function.
  calc
    P.map (fun ω ↦ J.restrict (X · ω))
        = volume.withDensity
            (fun x : J → ℝ ↦
              ENNReal.ofReal
                (∏ j : J, gaussianPDFReal (m j) ⟨σ j ^ 2, le_of_lt (hσ j)⟩ (x j))) :=
          h_density J
    _ = volume.withDensity
          (fun x ↦ (gaussianProductDensity (m := m) (σ := σ) hσ J x : ENNReal)) := by
          refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          let y : NNReal := gaussianProductDensity (m := m) (σ := σ) hσ J x
          change ENNReal.ofReal (y : ℝ) = (y : ENNReal)
          exact (ENNReal.coe_nnreal_eq y).symm

/-- The Gaussian product density factors into its singleton coordinate
densities. -/
private lemma gaussianProductDensity_factorizes {m σ : ι → ℝ} (hσ : ∀ i, 0 < σ i ^ 2) :
    ∀ (J : Finset ι) (x : J → ℝ),
      gaussianProductDensity (m := m) (σ := σ) hσ J x =
        ∏ j : J, gaussianProductDensity (m := m) (σ := σ) hσ ({j.1} : Finset ι) (fun _ ↦ x j) := by
  intro J x
  -- The singleton factors are exactly the coordinate Gaussian pdfs.
  apply Subtype.ext
  have hleft :
      ((gaussianProductDensity (m := m) (σ := σ) hσ J x : NNReal) : ℝ) =
        ∏ j : J, gaussianPDFReal (m j) ⟨σ j ^ 2, le_of_lt (hσ j)⟩ (x j) := rfl
  have hright :
      (((∏ j : J, gaussianProductDensity (m := m) (σ := σ) hσ ({j.1} : Finset ι) (fun _ ↦ x j)) :
          NNReal) : ℝ) =
        ∏ j : J,
          ((gaussianProductDensity (m := m) (σ := σ) hσ ({j.1} : Finset ι) (fun _ ↦ x j) :
            NNReal) : ℝ) := by
      simp
  calc
    ((gaussianProductDensity (m := m) (σ := σ) hσ J x : NNReal) : ℝ)
        = ∏ j : J, gaussianPDFReal (m j) ⟨σ j ^ 2, le_of_lt (hσ j)⟩ (x j) := hleft
    _ = ∏ j : J,
          ((gaussianProductDensity (m := m) (σ := σ) hσ ({j.1} : Finset ι) (fun _ ↦ x j) :
            NNReal) : ℝ) := by
          refine Finset.prod_congr rfl ?_
          intro j hj
          have hsingleton :
              ((gaussianProductDensity (m := m) (σ := σ) hσ ({j.1} : Finset ι) (fun _ ↦ x j) :
                  NNReal) : ℝ) =
                ∏ k : ({j.1} : Finset ι),
                  gaussianPDFReal (m k) ⟨σ k ^ 2, le_of_lt (hσ k)⟩ ((fun _ ↦ x j) k) := rfl
          rw [hsingleton]
          simp
    _ = (((∏ j : J, gaussianProductDensity (m := m) (σ := σ) hσ ({j.1} : Finset ι) (fun _ ↦ x j)) :
          NNReal) : ℝ) := hright.symm

/-- A singleton joint law with the Gaussian product density gives `X i` the Gaussian
law with mean `m i` and variance `σ i ^ 2`. -/
private lemma singletonJointLaw_eq_gaussianReal {P : Measure Ω} {X : ι → Ω → ℝ}
    {m σ : ι → ℝ} (hX : ∀ i, Measurable (X i)) (hσ : ∀ i, 0 < σ i ^ 2)
    (h_density :
      ∀ J : Finset ι,
        P.map (fun ω ↦ J.restrict (X · ω)) =
          volume.withDensity
            (fun x : J → ℝ ↦
              ENNReal.ofReal
                (∏ j : J, gaussianPDFReal (m j) ⟨σ j ^ 2, le_of_lt (hσ j)⟩ (x j))))
    (i : ι) :
    P.map (X i) = gaussianReal (m i) ⟨σ i ^ 2, le_of_lt (hσ i)⟩ := by
  classical
  let g : (({i} : Finset ι) → ℝ) → ENNReal := fun x ↦
    ENNReal.ofReal
      (∏ j : ({i} : Finset ι), gaussianPDFReal (m j) ⟨σ j ^ 2, le_of_lt (hσ j)⟩ (x j))
  have hg : Measurable g := by
    refine Measurable.ennreal_ofReal ?_
    exact Finset.measurable_prod Finset.univ fun j _ ↦
      (measurable_gaussianPDFReal (m j) ⟨σ j ^ 2, le_of_lt (hσ j)⟩).comp
        (continuous_apply j).measurable
  have hσ_ne : (⟨σ i ^ 2, le_of_lt (hσ i)⟩ : NNReal) ≠ 0 := by
    intro hzero
    exact (ne_of_gt (hσ i)) (congrArg (fun t : NNReal ↦ (t : ℝ)) hzero)
  calc
    P.map (X i) = volume.withDensity (fun t : ℝ ↦ g (fun _ ↦ t)) :=
      map_eq_withDensity_of_singleton_jointDensity i (hX i) g hg (h_density {i})
    _ = volume.withDensity (gaussianPDF (m i) ⟨σ i ^ 2, le_of_lt (hσ i)⟩) := by
          refine withDensity_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
          exact congrArg ENNReal.ofReal
            (singletonGaussianProductDensity_eq_gaussianPDFReal
              (m := m) (σ := σ) hσ i (fun _ ↦ t))
    _ = gaussianReal (m i) ⟨σ i ^ 2, le_of_lt (hσ i)⟩ := by
          exact (gaussianReal_of_var_ne_zero _ hσ_ne).symm

/-- Assume that each coordinate `X i` is measurable, that the variances satisfy
`σ i ^ 2 > 0`, and that every finite-dimensional joint law has the Gaussian product density
`x ↦ ∏ j, (2 * π * σ j ^ 2)^(-1 / 2) * exp (-(x j - m j)^2 / (2 * σ j ^ 2))`, expressed here via
`gaussianPDFReal`. Then the family is independent and each marginal has the Gaussian law
`N(m i, σ i ^ 2)`. -/
theorem iIndepFun_and_hasLaw_gaussianReal_of_jointDensity
    {P : Measure Ω} {X : ι → Ω → ℝ} {m σ : ι → ℝ}
    (hX : ∀ i, Measurable (X i))
    (hσ : ∀ i, 0 < σ i ^ 2)
    (h_density :
      ∀ J : Finset ι,
        P.map (fun ω ↦ J.restrict (X · ω)) =
          volume.withDensity
            (fun x : J → ℝ ↦
              ENNReal.ofReal
                (∏ j : J, gaussianPDFReal (m j) ⟨σ j ^ 2, le_of_lt (hσ j)⟩ (x j)))) :
    iIndepFun X P ∧
      ∀ i, HasLaw (X i) (gaussianReal (m i) ⟨σ i ^ 2, le_of_lt (hσ i)⟩) P := by
  classical
  have h_indep : iIndepFun X P :=
    (iIndepFun_iff_jointDensity_eq_prod P X
      (gaussianProductDensity (m := m) (σ := σ) hσ)
      hX
      (jointGaussianDensityContinuous (m := m) (σ := σ) hσ)
      (jointLaw_eq_withDensity_gaussianProductDensity (X := X) (m := m) (σ := σ) hσ h_density)).2
      (gaussianProductDensity_factorizes (m := m) (σ := σ) hσ)
  refine ⟨h_indep, ?_⟩
  intro i
  exact ⟨(hX i).aemeasurable, singletonJointLaw_eq_gaussianReal hX hσ h_density i⟩

end

end ProbabilityTheory
