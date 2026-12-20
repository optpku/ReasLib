/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalMap.Basic

/-!
# Domain of definition of rational maps of algebraic spaces

A rational map is defined at a point of `|X|` when some representative
partial map contains that point in its domain. The domain of definition
is the set of all such points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
  CategoryTheory.ConcreteCategory MorphismProperty Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace PartialMap

end PartialMap

namespace RationalMap

end RationalMap

namespace PartialMap

end PartialMap

namespace RationalMap

set_option backward.isDefEq.respectTransparency false in
private theorem representableDiagonal_of_mono {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {U X : D} [HasBinaryProduct U U] [HasBinaryProduct X X]
    (i : U ⟶ X) [Mono i]
    (hX : F.relativelyRepresentable (Limits.diag X)) :
    F.relativelyRepresentable (Limits.diag U) := by
  intro T a
  let b := a ≫ prod.map i i
  obtain ⟨Q, q, p, h⟩ := hX b
  let j := F.map q ≫ a ≫ prod.fst
  have hj : j ≫ i = p := by
    simpa [j, b] using (congrArg (fun k ↦ k ≫ prod.fst) h.w).symm
  have hk : (F.map q ≫ a ≫ prod.snd) ≫ i = p := by
    simpa [b] using (congrArg (fun k ↦ k ≫ prod.snd) h.w).symm
  have w : j ≫ Limits.diag U = F.map q ≫ a := by
    apply prod.hom_ext
    · simp [j]
    · simpa using (cancel_mono i).mp (hj.trans hk.symm)
  refine ⟨Q, q, j, IsPullback.of_isLimit (PullbackCone.IsLimit.mk w
    (fun c ↦ h.lift (c.fst ≫ i) c.snd ?_) ?_ ?_ ?_)⟩
  · calc
      (c.fst ≫ i) ≫ Limits.diag X =
          (c.fst ≫ Limits.diag U) ≫ prod.map i i := by
        simp only [Category.assoc, prod.diag_map]
      _ = c.snd ≫ b := by rw [c.condition, Category.assoc]
  · intro c
    apply (cancel_mono i).mp
    simp only [Category.assoc, hj, IsPullback.lift_fst]
  · intro c
    exact h.lift_snd _ _ _
  · intro c m hm hn
    apply h.hom_ext
    · simpa only [Category.assoc, hj, IsPullback.lift_fst] using
        congrArg (fun k ↦ k ≫ i) hm
    · simpa only [IsPullback.lift_snd] using hn

end RationalMap

namespace PartialMap

end PartialMap

end AlgebraicGeometry.AlgebraicSpace
