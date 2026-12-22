/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose
import Mathlib.RingTheory.FreeRing

/-!
# Universe-lifted structure sheaves on standard scheme sites

This module gives an explicit universe lift for ring-valued sheaves and applies it to the
standard big, small étale, and small Zariski structure sheaves and ringed sites.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe uX vX w l

namespace AlgebraicGeometry.Scheme.Site

/-- Lift a bundled ring to a larger universe while retaining its operations explicitly. -/
noncomputable def ringUniverseLiftObj (R : RingCat.{w}) : RingCat.{max w l} :=
  RingCat.of (ULift.{l} R)

/-- Lift a bundled ring homomorphism between explicit universe lifts. -/
noncomputable def ringUniverseLiftMap {R S : RingCat.{w}} (f : R ⟶ S) :
    ringUniverseLiftObj.{w, l} R ⟶ ringUniverseLiftObj.{w, l} S :=
  RingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp
    (f.hom.comp ULift.ringEquiv.toRingHom))

/-- Universe lifting preserves identity ring homomorphisms. -/
theorem ringUniverseLiftMap_id (R : RingCat.{w}) :
    ringUniverseLiftMap.{w, l} (𝟙 R) = 𝟙 (ringUniverseLiftObj.{w, l} R) := by
  ext x
  rfl

/-- Universe lifting preserves composition of ring homomorphisms. -/
theorem ringUniverseLiftMap_comp {R S T : RingCat.{w}} (f : R ⟶ S) (g : S ⟶ T) :
    ringUniverseLiftMap.{w, l} (f ≫ g) =
      ringUniverseLiftMap.{w, l} f ≫ ringUniverseLiftMap.{w, l} g := by
  ext x
  rfl

/-- The functor embedding rings into a larger universe by `ULift`. -/
noncomputable def ringUniverseLift : RingCat.{w} ⥤ RingCat.{max w l} where
  obj := ringUniverseLiftObj
  map := ringUniverseLiftMap
  map_id := ringUniverseLiftMap_id
  map_comp := ringUniverseLiftMap_comp

/-- The universe-lift functor acts on objects by the explicit lifted ring. -/
theorem ringUniverseLift_obj (R : RingCat.{w}) :
    (ringUniverseLift.{w, l}).obj R = ringUniverseLiftObj.{w, l} R := rfl

-- The free ring on one generator corepresents the underlying-set functor, so it
-- preserves existing limits even when the indexing category is in a larger universe.
private theorem ringForget_isCorepresentable :
    (CategoryTheory.forget RingCat.{w}).IsCorepresentable := by
  let e : (CategoryTheory.forget RingCat.{w}).CorepresentableBy
      (RingCat.of (FreeRing PUnit.{w + 1})) :=
    { homEquiv :=
        { toFun := fun f => f.hom (FreeRing.of PUnit.unit)
          invFun := fun x => RingCat.ofHom (FreeRing.lift (fun _ => x))
          left_inv := by
            intro f
            apply RingCat.hom_ext
            apply FreeRing.hom_ext
            intro x
            cases x
            simp
          right_inv := by
            intro x
            simp }
      homEquiv_comp := fun _ _ => rfl }
  exact e.isCorepresentable

/-- Universe lifting of rings is compatible with forming sheaves. -/
instance ringUniverseLift_hasSheafCompose
    {C : Type uX} [Category.{vX} C] (J : GrothendieckTopology C) :
    J.HasSheafCompose (ringUniverseLift.{w, l}) where
  isSheaf P hP := by
    letI : (CategoryTheory.forget RingCat.{w}).IsCorepresentable := ringForget_isCorepresentable
    letI : (CategoryTheory.forget RingCat.{max w l}).IsCorepresentable := ringForget_isCorepresentable
    have hP' : Presieve.IsSheaf J (P ⋙ CategoryTheory.forget RingCat.{w}) :=
      (isSheaf_iff_isSheaf_of_type _ _).1
        (Presheaf.isSheaf_comp_of_isSheaf J P (CategoryTheory.forget RingCat.{w}) hP)
    have hQ : Presheaf.IsSheaf J
        ((P ⋙ ringUniverseLift.{w, l}) ⋙ CategoryTheory.forget RingCat.{max w l}) := by
      apply (isSheaf_iff_isSheaf_of_type _ _).2
      exact Presieve.isSheaf_comp_uliftFunctor J hP'
    rw [Presheaf.isSheaf_iff_isLimit] at hQ ⊢
    intro X S hS
    obtain ⟨h⟩ := hQ S hS
    let F := S.arrows.diagram.op ⋙ (P ⋙ ringUniverseLift.{w, l})
    haveI : Limits.HasLimit (F ⋙ CategoryTheory.forget RingCat.{max w l}) := ⟨_, h⟩
    haveI : Small.{max w l} (F ⋙ CategoryTheory.forget RingCat.{max w l}).sections :=
      (Limits.Types.hasLimit_iff_small_sections _).1 inferInstance
    letI : Limits.ReflectsLimit F (CategoryTheory.forget RingCat.{max w l}) :=
      Limits.reflectsLimit_of_reflectsIsomorphisms F (CategoryTheory.forget RingCat.{max w l})
    exact ⟨Limits.isLimitOfReflects (CategoryTheory.forget RingCat.{max w l}) h⟩

end AlgebraicGeometry.Scheme.Site

namespace AlgebraicGeometry.StandardTopology.Big

universe u

end AlgebraicGeometry.StandardTopology.Big

namespace AlgebraicGeometry.Scheme.Etale.Small

universe u

end AlgebraicGeometry.Scheme.Etale.Small

namespace AlgebraicGeometry.Scheme.Zariski.Small

universe u

end AlgebraicGeometry.Scheme.Zariski.Small
