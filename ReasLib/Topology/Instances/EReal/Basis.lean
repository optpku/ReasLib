/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@4885723414c12d37f87f501b8d8b3115b62742f8:README.md (formalization Contributors column).
-/

module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Bases

public section

open Set
open scoped Topology

namespace EReal

/-- Open intervals with real endpoints and the lower and upper rays with real endpoints in
the extended real line. -/
abbrev realIntervalRayBasis : Set (Set EReal) :=
  {s | (∃ a b : ℝ, s = Ioo (a : EReal) (b : EReal)) ∨
      (∃ ξ : ℝ, s = Iio (ξ : EReal)) ∨
      ∃ ξ : ℝ, s = Ioi (ξ : EReal)}

/-- The open intervals with real endpoints, the lower rays containing `⊥`, and the upper rays
containing `⊤` form a basis for the canonical topology on the extended real line. -/
theorem isTopologicalBasis_realIntervalRayBasis :
    TopologicalSpace.IsTopologicalBasis realIntervalRayBasis := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · intro s hs
    rcases hs with hs | hs
    · rcases hs with ⟨a, b, rfl⟩
      exact isOpen_Ioo
    · rcases hs with hs | hs
      · rcases hs with ⟨ξ, rfl⟩
        exact isOpen_Iio
      · rcases hs with ⟨ξ, rfl⟩
        exact isOpen_Ioi
  · intro x u hx hu
    by_cases hbot : x = ⊥
    · subst hbot
      rcases mem_nhds_bot_iff.mp (IsOpen.mem_nhds hu hx) with ⟨ξ, hξ⟩
      exact ⟨Iio (ξ : EReal), Or.inr <| Or.inl ⟨ξ, rfl⟩, bot_lt_coe ξ, hξ⟩
    by_cases htop : x = ⊤
    · subst htop
      rcases mem_nhds_top_iff.mp (IsOpen.mem_nhds hu hx) with ⟨ξ, hξ⟩
      exact ⟨Ioi (ξ : EReal), Or.inr <| Or.inr ⟨ξ, rfl⟩, coe_lt_top ξ, hξ⟩
    lift x to ℝ using ⟨htop, hbot⟩
    have hnhds := IsOpen.mem_nhds hu hx
    rw [nhds_coe] at hnhds
    have hpre : Real.toEReal ⁻¹' u ∈ 𝓝 x := Filter.mem_map.mp hnhds
    rcases mem_nhds_iff_exists_Ioo_subset.mp hpre with ⟨a, b, hxab, hab⟩
    refine ⟨Ioo (a : EReal) (b : EReal), Or.inl ⟨a, b, rfl⟩, ?_, ?_⟩
    · simpa using hxab
    · rw [← image_coe_Ioo]
      exact image_subset_iff.mpr hab

end EReal
