/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Limits
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.Finite
public import ReasLib.CategoryTheory.Pretriangulated.CompactObject.Closure
import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.KProjective

/-!
# Finite-Cell Models of Compact Derived Objects

Finite-cell DG-modules define an object property in the intrinsic derived category through the
essential image of the module-to-derived functor.  This leaf owns finite-support factorization and
the identification of compact objects with the canonical retract closure of that property.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedModule.Derived

open PropertyP

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra.{u, v} R)

namespace FiniteCell

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem preservesColimit_of_functorRetract
    {C D J : Type*} [CategoryTheory.Category C] [CategoryTheory.Category D]
    [CategoryTheory.Category J] {K : J ⥤ C} {F G : C ⥤ D}
    (r : Retract F G) [PreservesColimit K G] : PreservesColimit K F where
  preserves {c} hc := by
    let hG := isColimitOfPreserves G hc
    let t (s : Cocone (K ⋙ F)) : Cocone (K ⋙ G) :=
      { pt := s.pt, ι := Functor.whiskerLeft K r.r ≫ s.ι }
    have hfac (s : Cocone (K ⋙ F)) (j : J) :
        G.map (c.ι.app j) ≫ hG.desc (t s) = r.r.app (K.obj j) ≫ s.ι.app j := by
      simpa [t] using hG.fac (t s) j
    refine ⟨{ desc := fun s ↦ r.i.app c.pt ≫ hG.desc (t s)
              fac := ?_
              uniq := ?_ }⟩
    · intro s j
      simp only [Functor.mapCocone_ι_app, Functor.comp_obj]
      rw [← Category.assoc, r.i.naturality, Category.assoc, hfac s j]
      rw [← Category.assoc, ← NatTrans.comp_app, r.retract]
      simp
    · intro s m hm
      have hr : r.r.app c.pt ≫ m = hG.desc (t s) := by
        apply hG.hom_ext
        intro j
        simp only [Functor.mapCocone_ι_app, Functor.comp_obj] at hm ⊢
        rw [← Category.assoc, r.r.naturality, Category.assoc, hm j, hfac s j]
      calc
        m = (r.i.app c.pt ≫ r.r.app c.pt) ≫ m := by
          rw [← NatTrans.comp_app, r.retract]
          simp
        _ = r.i.app c.pt ≫ hG.desc (t s) := by
          rw [Category.assoc, hr]

end FiniteCell

end DifferentialGradedModule.Derived
