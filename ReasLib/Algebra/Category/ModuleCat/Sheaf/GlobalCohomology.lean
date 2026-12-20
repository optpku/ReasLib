/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Module.MinimalAxioms
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-!
# Global-section scalars on module-sheaf cohomology

Compatible global sections of a sheaf of rings act on the cohomology of any
sheaf of modules through additive scalar endomorphisms of its underlying sheaf.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v w m h u' v'

namespace SheafOfModules.GlobalCohomology

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The ring of compatible global sections of a sheaf of rings. -/
abbrev sectionsRing (O : Sheaf J RingCat.{w}) : Type (max u w) :=
  RingCat.sectionsSubring O.obj

/-- Evaluation of a compatible global section at an object of the site. -/
def sectionsEval (O : Sheaf J RingCat.{w}) (U : Cᵒᵖ) :
    sectionsRing O →+* O.obj.obj U :=
  (Pi.evalRingHom (fun V ↦ O.obj.obj V) U).comp
    (RingCat.sectionsSubring O.obj).subtype

section Pullback

variable {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
variable (OX : Sheaf J RingCat.{w}) (OY : Sheaf K RingCat.{w})
variable (G : C ⥤ D) (η : G.op ⋙ OY.obj ⟶ OX.obj)

end Pullback

variable (O : Sheaf J RingCat.{w}) (F : SheafOfModules.{m} O)

variable [HasSheafify J AddCommGrpCat.{m}]
variable [HasExt.{h} (Sheaf J AddCommGrpCat.{m})]

end SheafOfModules.GlobalCohomology
