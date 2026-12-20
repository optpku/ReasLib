/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren, Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Probability.Density
public import Mathlib.Probability.Independence.Basic
public import ReasLib.MeasureTheory.Measure.PiWithDensity

/-!
# Independence and factorization of densities

A measurable real-valued family with continuous densities for its finite joint
laws is independent exactly when every such density factors pointwise into the
corresponding marginal densities. For a finite independent family with a joint
Lebesgue density, the canonical PDF factors into the marginal PDFs almost
everywhere. The module also relates a density on a singleton coordinate space to
the density of the corresponding real-valued marginal.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 2.
* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 4.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

universe u v

variable {Ω : Type u} {ι : Type v}

/-- Evaluation of a singleton restriction at its unique coordinate recovers `X i`. -/
private lemma funUnique_comp_singletonRestrict_eq {X : ι → Ω → ℝ} (i : ι) :
    (MeasurableEquiv.funUnique ({i} : Finset ι) ℝ) ∘
        (fun ω ↦ ({i} : Finset ι).restrict (X · ω)) = X i := by
  classical
  -- Unfold the singleton restriction and evaluate the unique coordinate.
  funext ω
  simp [Function.comp]

/-- Pushing a density on a singleton function space through `MeasurableEquiv.funUnique` gives
the density evaluated on constant tuples. -/
private lemma mapWithDensityFunUnique {α : Type*} [Unique α]
    (g : (α → ℝ) → ENNReal)
    (hg : Measurable g) :
    Measure.map (MeasurableEquiv.funUnique α ℝ) (volume.withDensity g) =
      volume.withDensity (fun t : ℝ ↦ g (fun _ ↦ t)) := by
  -- Specialize the general transport lemma to the singleton function-space equivalence.
  have h_inv (t : ℝ) : (MeasurableEquiv.funUnique α ℝ).symm t = fun _ ↦ t := by
    funext i
    change uniqueElim (α := fun _ : α ↦ ℝ) t i = t
    exact uniqueElim_const t i
  simpa only [h_inv] using
    MeasurePreserving.map_withDensity_equiv (e := MeasurableEquiv.funUnique α ℝ)
      (volume_preserving_funUnique α ℝ) g hg

variable [MeasurableSpace Ω]

/-- If the restriction of a real-valued family to `{i}` has measurable density `g`
with respect to product Lebesgue measure, then the measurable coordinate `X i` has
Lebesgue density `t ↦ g (fun _ ↦ t)`. -/
theorem map_eq_withDensity_of_singleton_jointDensity
    {μ : Measure Ω} {X : ι → Ω → ℝ} (i : ι) (hX : Measurable (X i))
    (g : (({i} : Finset ι) → ℝ) → ENNReal) (hg : Measurable g)
    (h_density :
      μ.map (fun ω ↦ ({i} : Finset ι).restrict (X · ω)) = volume.withDensity g) :
    μ.map (X i) = volume.withDensity (fun t : ℝ ↦ g (fun _ ↦ t)) := by
  have hrestrict_meas :
      Measurable (fun ω ↦ ({i} : Finset ι).restrict (X · ω)) :=
    Measurable.of_eval fun j ↦ by
      change Measurable (X j.1)
      rw [Finset.mem_singleton.mp j.2]
      exact hX
  rw [← funUnique_comp_singletonRestrict_eq (X := X) i,
    ← Measure.map_map (MeasurableEquiv.funUnique ({i} : Finset ι) ℝ).measurable hrestrict_meas,
    h_density]
  exact mapWithDensityFunUnique g hg

/-- A one-coordinate joint density gives the density of the corresponding marginal law
by evaluation on constant tuples. -/
private lemma singletonLaw_eq_withDensity (μ : Measure Ω) (X : ι → Ω → ℝ)
    (f : ∀ J : Finset ι, (J → ℝ) → NNReal) (hX : ∀ i, Measurable (X i))
    (hcont : ∀ J : Finset ι, Continuous (f J))
    (h_density :
      ∀ J : Finset ι,
        μ.map (fun ω ↦ J.restrict (X · ω)) =
          volume.withDensity (fun x ↦ (f J x : ENNReal))) :
    ∀ i : ι,
      μ.map (X i) =
        volume.withDensity (fun t : ℝ ↦ (f ({i} : Finset ι) (fun _ ↦ t) : ENNReal)) := by
  intro i
  exact map_eq_withDensity_of_singleton_jointDensity i (hX i)
    (fun x ↦ (f ({i} : Finset ι) x : ENNReal))
    ((ENNReal.continuous_coe.comp (hcont ({i} : Finset ι))).measurable) (h_density {i})

/-- Each finite restriction of an independent family has joint law equal to the product
of its marginal laws. -/
private lemma jointLaw_eq_piMarginalLaws_of_indep (μ : Measure Ω) (X : ι → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ) :
    ∀ J : Finset ι,
      μ.map (fun ω ↦ J.restrict (X · ω)) = Measure.pi (fun j : J ↦ μ.map (X j.1)) := by
  intro J
  have h_restrict : iIndepFun (fun j : J ↦ X j.1) μ :=
    h_indep.precomp (g := (Subtype.val : J → ι)) Subtype.val_injective
  -- We invoke the canonical finite-product characterization of independence on the subtype `J`.
  simpa only [Finset.restrict_def] using
    h_restrict.map_fun_eq_pi_map (fun j : J ↦ (hX j.1).aemeasurable)

/-- Two continuous nonnegative densities on a finite real product that induce the same
weighted Lebesgue measure are equal pointwise. -/
private lemma continuousDensity_eq_of_withDensity_eq {α : Type*} [Fintype α]
    {g h : (α → ℝ) → NNReal} (hg : Continuous g) (hh : Continuous h)
    (h_eq :
      volume.withDensity (fun x ↦ (g x : ENNReal)) =
        volume.withDensity (fun x ↦ (h x : ENNReal))) :
    g = h := by
  have h_ae :
      (fun x : α → ℝ ↦ ((g x : NNReal) : ENNReal)) =ᵐ[volume]
        fun x : α → ℝ ↦ ((h x : NNReal) : ENNReal) :=
    (withDensity_eq_iff_of_sigmaFinite
      ((ENNReal.continuous_coe.comp hg).measurable.aemeasurable)
      ((ENNReal.continuous_coe.comp hh).measurable.aemeasurable)).mp h_eq
  have h_eq_coe :
      (fun x : α → ℝ ↦ ((g x : NNReal) : ENNReal)) =
        fun x : α → ℝ ↦ ((h x : NNReal) : ENNReal) :=
    (Continuous.ae_eq_iff_eq (μ := volume)
      (ENNReal.continuous_coe.comp hg) (ENNReal.continuous_coe.comp hh)).mp h_ae
  exact funext fun x ↦ ENNReal.coe_injective (congrFun h_eq_coe x)

/-- If every finite joint law of a measurable real-valued family has a continuous density with
respect to product Lebesgue measure, then the family is independent if and only if each joint
density factors pointwise as the product of the corresponding one-dimensional densities. -/
theorem iIndepFun_iff_jointDensity_eq_prod (μ : Measure Ω) (X : ι → Ω → ℝ)
    (f : ∀ J : Finset ι, (J → ℝ) → NNReal) (hX : ∀ i, Measurable (X i))
    (hcont : ∀ J : Finset ι, Continuous (f J))
    (h_density :
      ∀ J : Finset ι,
        μ.map (fun ω ↦ J.restrict (X · ω)) =
          volume.withDensity (fun x ↦ (f J x : ENNReal))) :
    iIndepFun X μ ↔
      ∀ (J : Finset ι) (x : J → ℝ),
        f J x = ∏ j : J, f ({j.1} : Finset ι) (fun _ ↦ x j) := by
  constructor
  · intro h_indep J x
    -- Local instance justification (proof-local temporary data): independence gives the probability instance used to infer marginal finiteness.
    letI : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
    have h_singleton := singletonLaw_eq_withDensity μ X f hX hcont h_density
    have hcoord_meas (j : J) :
        Measurable (fun t : ℝ ↦ (f ({j.1} : Finset ι) (fun _ ↦ t) : ENNReal)) := by
      exact
        (ENNReal.continuous_coe.comp <|
          (hcont ({j.1} : Finset ι)).comp (continuous_pi fun _ ↦ continuous_id)).measurable
    have hprod_cont :
        Continuous (fun y : J → ℝ ↦ ∏ j : J, f ({j.1} : Finset ι) (fun _ ↦ y j)) := by
      refine continuous_finsetProd _ fun j _ ↦ ?_
      exact (hcont ({j.1} : Finset ι)).comp (continuous_pi fun _ ↦ continuous_apply j)
    -- Local instance justification (proof-local temporary data): finite weighted marginal laws supply sigma-finiteness for the product-density formula.
    haveI : ∀ j : J,
        IsFiniteMeasure
          (volume.withDensity (fun t : ℝ ↦ (f ({j.1} : Finset ι) (fun _ ↦ t) : ENNReal))) :=
      fun j ↦ by
        rw [← h_singleton j.1]
        exact Measure.isFiniteMeasure_map μ (X j.1)
    have h_density_eq :
        volume.withDensity (fun y : J → ℝ ↦ (f J y : ENNReal)) =
          volume.withDensity
            (fun y : J → ℝ ↦
              ((∏ j : J, f ({j.1} : Finset ι) (fun _ ↦ y j) : NNReal) : ENNReal)) := by
      calc
        volume.withDensity (fun y : J → ℝ ↦ (f J y : ENNReal))
            = μ.map (fun ω ↦ J.restrict (X · ω)) := by
              symm
              exact h_density J
        _ = Measure.pi (fun j : J ↦ μ.map (X j.1)) := by
              exact jointLaw_eq_piMarginalLaws_of_indep μ X hX h_indep J
        _ = Measure.pi
              (fun j : J ↦
                volume.withDensity (fun t : ℝ ↦ (f ({j.1} : Finset ι) (fun _ ↦ t) : ENNReal))) := by
              congr 1
              funext j
              exact h_singleton j.1
        _ = volume.withDensity
              (fun y : J → ℝ ↦
                ((∏ j : J, f ({j.1} : Finset ι) (fun _ ↦ y j) : NNReal) : ENNReal)) := by
              simpa using
                (Measure.pi_withDensity_volume
                  (g := fun j : J ↦ fun t : ℝ ↦
                    (f ({j.1} : Finset ι) (fun _ ↦ t) : ENNReal))
                  hcoord_meas)
    -- Uniqueness of continuous densities turns the measure equality into the pointwise formula.
    exact congrFun
      (continuousDensity_eq_of_withDensity_eq
        (hg := hcont J) (hh := hprod_cont) h_density_eq) x
  · intro h_factor
    have h_empty_density :
        volume.withDensity (fun x : (∅ : Finset ι) → ℝ ↦ (f (∅ : Finset ι) x : ENNReal)) =
          (volume : Measure ((∅ : Finset ι) → ℝ)) := by
      have h_empty_fun :
          (fun x : (∅ : Finset ι) → ℝ ↦ (f (∅ : Finset ι) x : ENNReal)) = 1 := by
        funext x
        simpa using congrArg (fun r : NNReal ↦ (r : ENNReal)) (h_factor (∅ : Finset ι) x)
      rw [withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ congrFun h_empty_fun x),
        withDensity_one]
    have h_prob_univ : μ Set.univ = 1 := by
      have hrestrict_empty_meas :
          Measurable (fun ω ↦ (∅ : Finset ι).restrict (X · ω)) :=
        Measurable.of_eval fun j ↦ hX j.1
      calc
        μ Set.univ = (μ.map (fun ω ↦ (∅ : Finset ι).restrict (X · ω))) Set.univ := by
          rw [Measure.map_apply hrestrict_empty_meas MeasurableSet.univ, Set.preimage_univ]
        _ = (volume : Measure ((∅ : Finset ι) → ℝ)) Set.univ := by
          rw [h_density (∅ : Finset ι), h_empty_density]
        _ = 1 := by
          rw [Measure.volume_pi_eq_dirac (α := fun _ : (∅ : Finset ι) ↦ ℝ)]
          simp
    -- Local instance justification (proof-local temporary data): the product-law criterion requires mass one, supplied by the empty joint law.
    letI : IsProbabilityMeasure μ := ⟨h_prob_univ⟩
    have h_singleton := singletonLaw_eq_withDensity μ X f hX hcont h_density
    refine iIndepFun_iff_finset.mpr ?_
    intro J
    refine (iIndepFun_iff_map_fun_eq_pi_map
      (μ := μ) (f := fun j : J ↦ X j.1) (fun j ↦ (hX j.1).aemeasurable)).mpr ?_
    have hcoord_meas (j : J) :
        Measurable (fun t : ℝ ↦ (f ({j.1} : Finset ι) (fun _ ↦ t) : ENNReal)) := by
      exact
        (ENNReal.continuous_coe.comp <|
          (hcont ({j.1} : Finset ι)).comp (continuous_pi fun _ ↦ continuous_id)).measurable
    -- Local instance justification (proof-local temporary data): finite weighted marginal laws supply sigma-finiteness for the product-density formula.
    haveI : ∀ j : J,
        IsFiniteMeasure
          (volume.withDensity (fun t : ℝ ↦ (f ({j.1} : Finset ι) (fun _ ↦ t) : ENNReal))) :=
      fun j ↦ by
        rw [← h_singleton j.1]
        exact Measure.isFiniteMeasure_map μ (X j.1)
    have h_prod_density :
        (fun y : J → ℝ ↦ (f J y : ENNReal)) =
          fun y : J → ℝ ↦
            ((∏ j : J, f ({j.1} : Finset ι) (fun _ ↦ y j) : NNReal) : ENNReal) := by
      funext y
      simpa using congrArg (fun r : NNReal ↦ (r : ENNReal)) (h_factor J y)
    have h_joint_eq_prod :
        μ.map (fun ω ↦ J.restrict (X · ω)) =
          Measure.pi (fun j : J ↦ μ.map (X j.1)) := by
      calc
        μ.map (fun ω ↦ J.restrict (X · ω))
            = volume.withDensity (fun y : J → ℝ ↦ (f J y : ENNReal)) := h_density J
        _ = volume.withDensity
              (fun y : J → ℝ ↦
                ((∏ j : J, f ({j.1} : Finset ι) (fun _ ↦ y j) : NNReal) : ENNReal)) := by
              rw [withDensity_congr_ae <|
                Filter.Eventually.of_forall fun y ↦ congrFun h_prod_density y]
        _ = Measure.pi
              (fun j : J ↦
                volume.withDensity (fun t : ℝ ↦ (f ({j.1} : Finset ι) (fun _ ↦ t) : ENNReal))) := by
              symm
              simpa using
                (Measure.pi_withDensity_volume
                  (g := fun j : J ↦ fun t : ℝ ↦
                    (f ({j.1} : Finset ι) (fun _ ↦ t) : ENNReal))
                  hcoord_meas)
        _ = Measure.pi (fun j : J ↦ μ.map (X j.1)) := by
              congr 1
              funext j
              exact (h_singleton j.1).symm
    exact h_joint_eq_prod

/-- If a finite family of real random variables is independent and its joint law has a
Lebesgue density, the joint PDF agrees almost everywhere with the product of the marginal
PDFs with respect to product Lebesgue measure. -/
theorem iIndepFun.pdf_pi_ae_eq_prod [Fintype ι]
    {μ : Measure Ω} {X : ι → Ω → ℝ}
    [hJoint : HasPDF (fun ω i ↦ X i ω) μ volume] (h : iIndepFun X μ) :
    pdf (fun ω i ↦ X i ω) μ volume =ᵐ[volume] fun z ↦ ∏ i, pdf (X i) μ volume (z i) := by
  -- Local instance justification (proof-local temporary data): independence gives the probability measure needed for marginal Lebesgue decomposition and finiteness.
  haveI : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hJointMeas := hJoint.aemeasurable'
  -- Each marginal inherits absolute continuity by coordinate evaluation.
  have hMarginal (i : ι) : HasPDF (X i) μ volume := by
    have heval := Measure.quasiMeasurePreserving_eval (fun _ ↦ (volume : Measure ℝ)) i
    have hmeas : AEMeasurable (X i) μ :=
      heval.measurable.aemeasurable.comp_aemeasurable hJointMeas
    refine (Real.hasPDF_iff_of_aemeasurable hmeas).2 ?_
    calc
      Measure.map (X i) μ =
          Measure.map (Function.eval i) (Measure.map (fun ω j ↦ X j ω) μ) :=
        (AEMeasurable.map_map_of_aemeasurable heval.measurable.aemeasurable hJointMeas).symm
      _ ≪ volume :=
        (hJoint.absolutelyContinuous'.map heval.measurable).trans heval.absolutelyContinuous
  have hMarginalLaw (i : ι) :
      Measure.map (X i) μ = volume.withDensity (pdf (X i) μ volume) :=
    map_eq_withDensity_pdf (X i) μ volume (hX := hMarginal i)
  have hProductMeas : Measurable (fun z : ι → ℝ ↦ ∏ i, pdf (X i) μ volume (z i)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_pdf (X i) μ volume).comp (measurable_pi_apply i)
  apply (pdf.eq_of_map_eq_withDensity' _ hProductMeas.aemeasurable).mp
  calc
    Measure.map (fun ω i ↦ X i ω) μ = Measure.pi (fun i ↦ Measure.map (X i) μ) :=
      h.map_fun_eq_pi_map (fun i ↦ (hMarginal i).aemeasurable')
    _ = Measure.pi (fun i ↦ volume.withDensity (pdf (X i) μ volume)) := by
      simp only [hMarginalLaw]
    _ = volume.withDensity (fun z : ι → ℝ ↦ ∏ i, pdf (X i) μ volume (z i)) := by
      -- Local instance justification (proof-local temporary data): the product-density formula needs coordinate sigma-finiteness, supplied by the finite marginal laws.
      haveI : ∀ i, SigmaFinite (volume.withDensity (pdf (X i) μ volume)) := fun i ↦ by
        rw [← hMarginalLaw i]
        infer_instance
      exact Measure.pi_withDensity_volume _ (fun i ↦ measurable_pdf (X i) μ volume)

end ProbabilityTheory
