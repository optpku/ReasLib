/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Distribution.BoundedVariation.Extension
public import ReasLib.Analysis.Distribution.BoundedVariation.Normed

/-!
# Bounded BV extension on open Euclidean domains

The analytic extension property is used for BV embeddings and compactness.
Bounded Lipschitz domains admit such extensions after a fixed cutoff.
The property requires neither compactness nor finite approximation of a BV ball.
-/

namespace VariationalRegularization

#check (_root_.VariationalRegularization.HasBoundedBVExtension :
  ∀ {d : ℕ}, TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) → Prop)

#check (@_root_.VariationalRegularization.HasBoundedBVExtension.exists_extension :
  ∀ {d : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    [HasBoundedBVExtension Ω],
    ∃ E : BV Ω →L[ℝ] BV (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))),
      ∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧
        (∀ u : BV Ω, (E u).toL1 =ᵐ[domainMeasure Ω] u.toL1) ∧
        (∀ u : BV Ω,
          ∀ᵐ x ∂domainMeasure (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))),
            x ∉ K → (E u).toL1 x = 0))

/- vogel | Chap08.Theorem_8_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_16.DomainRegularity -/
#check (_root_.VariationalRegularization.HasBoundedBVExtension.exists_extension_with_bound :
  ∀ {d : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    [HasBoundedBVExtension Ω],
    ∃ E : BV Ω →L[ℝ] BV (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))),
      ∃ K : Set (EuclideanSpace ℝ (Fin d)), ∃ C : ℝ,
        IsCompact K ∧ 0 ≤ C ∧
        (∀ u : BV Ω, (E u).toL1 =ᵐ[domainMeasure Ω] u.toL1) ∧
        (∀ u : BV Ω,
          ∀ᵐ x ∂domainMeasure (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))),
            x ∉ K → (E u).toL1 x = 0) ∧
        (∀ u : BV Ω, ‖E u‖ ≤ C * ‖u‖))

end VariationalRegularization
