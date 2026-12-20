/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron.LinearImage
public import ReasLib.Analysis.Convex.RecessionCone.LinealityProjection
import ReasLib.Analysis.Convex.RecessionCone.MinkowskiSum
import ReasLib.Analysis.Convex.RecessionCone.Calculus

/-!
# Closed sums and differences with a polyhedron

The Minkowski difference `P - C` of a polyhedron and a closed convex
set is closed if their common recession directions lie in the lineality
space of `C`. Applying the difference criterion to `-C` gives closedness
of `P + C` when each recession direction of `P` whose negative is a
recession direction of `C` is also a recession direction of `C`.

A pullback lemma recovers a set difference from its linear images when
the second set is a union of fibers.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 20.
-/

public section

open scoped Pointwise

/-- Pulling a difference of images back along a linear map recovers the
original difference if the right set contains each fiber that it meets. -/
theorem LinearMap.preimage_image_sub_image {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (p : E →ₗ[ℝ] F) (A B : Set E) (hB : B = p ⁻¹' (p '' B)) :
    p ⁻¹' ((p '' A) - (p '' B)) = A - B := by
  ext x
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩
    refine ⟨a, ha, a - x, ?_, sub_sub_cancel a x⟩
    rw [hB]
    exact ⟨b, hb, by rw [map_sub, ← hab, sub_sub_cancel]⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨p a, ⟨a, ha, rfl⟩, p b, ⟨b, hb, rfl⟩, (map_sub p a b).symm⟩

namespace is_polyhedron

variable {n : ℕ} {P C : Set (Fin n → ℝ)}

/-- The difference of a polyhedron and a closed convex set is closed if their
common recession directions lie in the lineality of the latter. -/
theorem isClosed_sub (hP : is_polyhedron P) (hC : Convex ℝ C) (hc : IsClosed C)
    (hrec : recessionCone ℝ P ∩ recessionCone ℝ C ⊆ linealitySpace ℝ C) :
    IsClosed (P - C) := by
  classical
  obtain h₁ | h₁ := P.eq_empty_or_nonempty
  · simp [h₁]
  obtain h₂ | h₂ := C.eq_empty_or_nonempty
  · simp [h₂]
  obtain ⟨L, hL, W, hWL, p, hker, hrange, hfix, _⟩ :=
    exists_projection_complement_lineality hC h₂
  obtain ⟨hpre, hW, _⟩ :=
    preimage_image_eq_of_ker_eq_coordinateLineality hC h₂ hWL hker hrange hL
  have hfiber {x} : x ∈ C ↔ p x ∈ p '' C := Set.ext_iff.mp hpre x
  have hslice : p '' C = C ∩ (W : Set _) := by
    ext x
    constructor
    · intro hx
      exact ⟨hfiber.mpr (by rwa [hfix x (hW hx)]), hW hx⟩
    · rintro ⟨hx, hw⟩
      exact ⟨x, hx, hfix x hw⟩
  rw [← p.preimage_image_sub_image P C hpre]
  apply IsClosed.preimage p.continuous_of_finiteDimensional
  apply isClosed_sub_of_noCommonRecessionDirections n _ _ (h₁.image p) (h₂.image p)
    (linearImage_isPolyhedron_of_polyhedron p P hP).isClosed
    (hslice ▸ hc.inter W.closed_of_finiteDimensional)
    (hP.convex.linear_image p) (hC.linear_image p)
  intro z hz hzP hzC
  obtain ⟨y, hy, rfl⟩ := (recessionCone_linearImage_eq_image_recessionCone_of_polyhedron
    p P hP h₁ ▸ (show z ∈ recessionCone ℝ (p '' P) from hzP))
  have hyC : y ∈ recessionCone ℝ C := by
    intro x hx t ht
    apply hfiber.mpr
    simpa only [map_add, map_smul] using hzC (hfiber.mp hx) t ht
  apply hz
  apply LinearMap.mem_ker.mp
  rw [hker]
  change y ∈ (L : Set _)
  rw [hL]
  have h := hrec ⟨hy, hyC⟩
  rw [linealitySpace_eq_recessionCone_inter_neg] at h
  exact ⟨h.2, h.1⟩

/-- The sum of a polyhedron and a closed convex set is closed if every
opposed recession direction is a lineality direction of the second set. -/
theorem isClosed_add (hP : is_polyhedron P) (hC : Convex ℝ C) (hc : IsClosed C)
    (hrec : ∀ y ∈ recessionCone ℝ P, -y ∈ recessionCone ℝ C → y ∈ recessionCone ℝ C) :
    IsClosed (P + C) := by
  suffices IsClosed (P - (-C)) by simpa only [sub_neg_eq_add] using this
  apply hP.isClosed_sub hC.neg hc.neg
  rintro y ⟨hy, hn⟩
  rw [linealitySpace_eq_recessionCone_inter_neg]
  refine ⟨hn, ?_⟩
  change -y ∈ Set.rayRecessionCone ℝ (-C)
  apply (recessionCone_neg_set_iff C (-y)).mpr
  rw [neg_neg]
  exact hrec y hy ((recessionCone_neg_set_iff C y).mp hn)

end is_polyhedron
