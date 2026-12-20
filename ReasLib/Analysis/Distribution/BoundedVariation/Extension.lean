/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Distribution.BoundedVariation.Normed

/-!
# Compactly supported extension of functions of bounded variation

On an open Euclidean domain, the BV extension property gives a bounded linear
extension to ambient BV with one compact set supporting all its images.
-/

public section

noncomputable section

namespace VariationalRegularization

/-- An open Euclidean domain has the bounded BV extension property if a bounded real
linear map extends `BV(Ω)` to ambient `BV`, agrees almost everywhere on `Ω`,
and sends every input to a function vanishing almost everywhere outside one fixed
compact set. The extension may be nonzero on both sides of the boundary,
so the property requires no zero boundary trace. -/
class HasBoundedBVExtension {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) : Prop where
  exists_extension :
    ∃ E : BV Ω →L[ℝ] BV (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))),
      ∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧
        (∀ u : BV Ω, (E u).toL1 =ᵐ[domainMeasure Ω] u.toL1) ∧
        (∀ u : BV Ω,
          ∀ᵐ x ∂domainMeasure (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))),
            x ∉ K → (E u).toL1 x = 0)

/-- On the empty open domain the zero map gives a bounded BV extension supported
in the empty compact set. -/
instance instHasBoundedBVExtensionBot {d : ℕ} :
    HasBoundedBVExtension (⊥ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) where
  exists_extension := by
    have hmeasure :
        domainMeasure (⊥ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) = 0 := by
      rw [domainMeasure_def, TopologicalSpace.Opens.coe_bot, MeasureTheory.Measure.restrict_empty]
    have hae :
        MeasureTheory.ae (domainMeasure
          (⊥ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))) = ⊥ := by
      rw [hmeasure, MeasureTheory.ae_zero]
    refine ⟨0, ∅, isCompact_empty, ?_, ?_⟩
    · intro u
      simp only [Filter.EventuallyEq, hae, Filter.eventually_bot]
    · intro u
      rw [zero_apply, BV.toL1_zero]
      filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ 1
        (domainMeasure (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))))] with x hx
      exact fun _ ↦ hx

/-- The extension controls the full BV norm, hence both its ambient `L¹` norm
and its variation, by a fixed multiple of the original BV norm. -/
theorem HasBoundedBVExtension.exists_extension_with_bound {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    [HasBoundedBVExtension Ω] :
    ∃ E : BV Ω →L[ℝ] BV (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))),
      ∃ K : Set (EuclideanSpace ℝ (Fin d)), ∃ C : ℝ,
        IsCompact K ∧ 0 ≤ C ∧
        (∀ u : BV Ω, (E u).toL1 =ᵐ[domainMeasure Ω] u.toL1) ∧
        (∀ u : BV Ω,
          ∀ᵐ x ∂domainMeasure (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))),
            x ∉ K → (E u).toL1 x = 0) ∧
        (∀ u : BV Ω, ‖E u‖ ≤ C * ‖u‖) := by
  obtain ⟨E, K, hK, hrestrict, hsupport⟩ :=
    HasBoundedBVExtension.exists_extension (Ω := Ω)
  exact ⟨E, K, ‖E‖, hK, norm_nonneg E, hrestrict, hsupport, E.le_opNorm⟩

end VariationalRegularization
