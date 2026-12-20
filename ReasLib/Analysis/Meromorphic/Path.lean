/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Meromorphic functions on analytic paths

Passing to normal form along a locally nonconstant analytic path preserves
almost every value. On compact arcs with no poles the normal form gives
interval integrability, even at removable singularities.
-/

public section

open Complex Filter Topology Set MeasureTheory

/-- Equality outside a relatively discrete set gives almost-everywhere
equality along nonconstant analytic arcs. -/
lemma ae_eq_of_codiscreteWithin_along_path
    {f g : ℂ → ℂ} {R : Set ℂ}
    (heq : f =ᶠ[Filter.codiscreteWithin R] g)
    {a b : ℝ} {φ : ℝ → ℂ}
    (hφ_an : AnalyticOnNhd ℝ φ (Set.uIcc a b))
    (hφ_nonconst : ∀ x ∈ Set.uIcc a b, ¬Filter.EventuallyConst φ (nhds x))
    (hφ_maps : Set.MapsTo φ (Set.uIcc a b) R) :
    (fun x ↦ f (φ x)) =ᵐ[MeasureTheory.volume.restrict (Set.uIoc a b)] (fun x ↦ g (φ x)) := by
  apply ae_restrict_le_codiscreteWithin measurableSet_uIoc
  change {x : ℝ | f (φ x) = g (φ x)} ∈ Filter.codiscreteWithin (Set.uIoc a b)
  simpa [Set.preimage] using Filter.codiscreteWithin_mono Set.uIoc_subset_uIcc
    (hφ_an.preimage_mem_codiscreteWithin hφ_nonconst
      (Filter.codiscreteWithin_mono
        (by intro s hs; rcases hs with ⟨x, hx, rfl⟩; exact hφ_maps hx) heq))


namespace MeromorphicOn

variable {f : ℂ → ℂ} {U : Set ℂ} {φ : ℝ → ℂ} {s : Set ℝ} {a b : ℝ}

theorem continuousOn_normalForm_comp (hf : MeromorphicOn f U)
    (hφ : ContinuousOn φ s) (hm : MapsTo φ s U)
    (ho : ∀ x ∈ s, 0 ≤ meromorphicOrderAt f (φ x)) :
    ContinuousOn (fun x ↦ toMeromorphicNFOn f U (φ x)) s := by
  intro x hx
  have h := (meromorphicNFOn_toMeromorphicNFOn f U (hm hx)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    (by rw [meromorphicOrderAt_toMeromorphicNFOn hf (hm hx)]; exact ho x hx)
  exact h.continuousAt.comp_continuousWithinAt (hφ x hx)

theorem aestronglyMeasurable_comp (hf : MeromorphicOn f U) (hs : MeasurableSet s)
    (hφ : AnalyticOnNhd ℝ φ s) (hn : ∀ x ∈ s, ¬EventuallyConst φ (𝓝 x))
    (hm : MapsTo φ s U) (ho : ∀ x ∈ s, 0 ≤ meromorphicOrderAt f (φ x)) :
    AEStronglyMeasurable (fun t ↦ f (φ t)) (volume.restrict s) := by
  refine ((hf.continuousOn_normalForm_comp hφ.continuousOn hm ho).aestronglyMeasurable hs).congr ?_
  apply Filter.EventuallyEq.symm
  apply ae_restrict_le_codiscreteWithin hs
  exact hφ.preimage_mem_codiscreteWithin hn
    (codiscreteWithin_mono (mapsTo_iff_image_subset.mp hm) (toMeromorphicNFOn_eqOn_codiscrete hf))

theorem intervalIntegrable_comp (hf : MeromorphicOn f U)
    (hφ : AnalyticOnNhd ℝ φ (uIcc a b)) (hn : ∀ x ∈ uIcc a b, ¬EventuallyConst φ (𝓝 x))
    (hm : MapsTo φ (uIcc a b) U) (ho : ∀ x ∈ uIcc a b, 0 ≤ meromorphicOrderAt f (φ x)) :
    IntervalIntegrable (fun t ↦ f (φ t)) volume a b :=
  (hf.continuousOn_normalForm_comp hφ.continuousOn hm ho).intervalIntegrable.congr_ae
    (ae_eq_of_codiscreteWithin_along_path (toMeromorphicNFOn_eqOn_codiscrete hf) hφ hn hm).symm

end MeromorphicOn
