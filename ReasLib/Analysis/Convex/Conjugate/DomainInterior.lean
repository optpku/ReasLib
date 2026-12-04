/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Envelope
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
import ReasLib.Analysis.Convex.EpigraphInterior
import Mathlib.Tactic.Linarith

/-!
# Relative interiors of conjugate domains

A proper extended-real convex function on a finite-dimensional coordinate
space and its Fenchel conjugate both have effective domains with nonempty
relative interiors. These witnesses are used in qualification conditions
for Fenchel duality and infimal convolution. The module also shows that
the relative interior of the whole coordinate space is the whole space.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), the source for the
  credited ReasBook project.
-/

public section

/-- Every coordinate vector lies in the relative interior of the whole space. -/
theorem mem_euclideanRelativeInterior_fin_univ {n : ℕ} (x : Fin n → ℝ) :
    x ∈ euclideanRelativeInterior_fin n (Set.univ : Set (Fin n → ℝ)) := by
  rw [euclideanRelativeInterior_fin_eq_intrinsicInterior]
  exact interior_subset_intrinsicInterior (by simp)

namespace ERealConvex

/-- Properness gives relative-interior witnesses for both `dom f` and
`dom f⋆`, which are the qualification data used later for Fenchel duality and infimal
convolution. -/
lemma relativeInterior_effectiveDomain_and_conjugate_nonempty {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) :
    (∃ x0, x0 ∈ euclideanRelativeInterior_fin n (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)) ∧
      (∃ xStar0, xStar0 ∈ euclideanRelativeInterior_fin n
        (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fenchelConjugate f))) := by
  have hconv : ConvexFunction f := by
    -- Properness packages convexity on all of `ℝ^n`.
    simpa [ConvexFunction] using hf_proper.1
  rcases hf_proper.2.1 with ⟨⟨x0, μ0⟩, hx0μ0⟩
  have hxlt : ∃ x : Fin n → ℝ, f x < ((μ0 + 1 : ℝ) : EReal) := by
    -- A finite epigraph point lets us choose a real level strictly above the sampled value.
    refine ⟨x0, ?_⟩
    exact lt_of_le_of_lt hx0μ0.2
      (by exact_mod_cast (show μ0 < μ0 + 1 by linarith))
  rcases exists_lt_on_ri_effectiveDomain_of_convexFunction
      (n := n) (f := f) hconv (α := μ0 + 1) hxlt with ⟨x, hxri, hxlt'⟩
  have hfStar_proper :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fenchelConjugate f) :=
    proper_fenchelConjugate_of_proper (n := n) (f := f) hf_proper
  have hconvStar : ConvexFunction (fenchelConjugate f) := by
    -- The conjugate of a proper convex function is again proper convex, hence convex.
    simpa [ConvexFunction] using hfStar_proper.1
  rcases hfStar_proper.2.1 with ⟨⟨xStar0, μStar0⟩, hxStar0μ0⟩
  have hxStarlt :
      ∃ xStar : Fin n → ℝ, fenchelConjugate f xStar < ((μStar0 + 1 : ℝ) : EReal) := by
    -- Apply the same relative-interior argument to the conjugate.
    refine ⟨xStar0, ?_⟩
    exact lt_of_le_of_lt hxStar0μ0.2
      (by exact_mod_cast (show μStar0 < μStar0 + 1 by linarith))
  rcases exists_lt_on_ri_effectiveDomain_of_convexFunction
      (n := n) (f := fenchelConjugate f) hconvStar (α := μStar0 + 1) hxStarlt with
    ⟨xStar, hxStarri, hxStarlt'⟩
  have hpreimageDomF :
      ((fun y : EuclideanSpace ℝ (Fin n) ↦ (y : Fin n → ℝ)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) =
        ((EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)).symm ''
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) := by
    ext y
    constructor
    · intro hy
      exact ⟨(y : Fin n → ℝ), hy, by simp⟩
    · rintro ⟨u, hu, rfl⟩
      simpa [Set.mem_preimage]
  have hpreimageDomFStar :
      ((fun y : EuclideanSpace ℝ (Fin n) ↦ (y : Fin n → ℝ)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fenchelConjugate f)) =
        ((EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)).symm ''
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fenchelConjugate f)) := by
    ext y
    constructor
    · intro hy
      exact ⟨(y : Fin n → ℝ), hy, by simp⟩
    · rintro ⟨u, hu, rfl⟩
      simpa [Set.mem_preimage]
  refine ⟨?_, ?_⟩
  · -- Convert the Euclidean-space relative-interior statement back to `Fin n → ℝ`.
    refine ⟨(x : Fin n → ℝ), ?_⟩
    exact
      (mem_euclideanRelativeInterior_fin_iff
        (n := n) (C := effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)
        (x := (x : Fin n → ℝ))).2
        (by simpa [hpreimageDomF] using hxri)
  · -- The same coordinate conversion works for the conjugate domain.
    refine ⟨(xStar : Fin n → ℝ), ?_⟩
    exact
      (mem_euclideanRelativeInterior_fin_iff
        (n := n)
        (C := effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fenchelConjugate f))
        (x := (xStar : Fin n → ℝ))).2
        (by simpa [hpreimageDomFStar] using hxStarri)

end ERealConvex
