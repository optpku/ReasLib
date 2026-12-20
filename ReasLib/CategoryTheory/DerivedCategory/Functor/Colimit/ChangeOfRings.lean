/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Additive
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.CategoryTheory.Functor.Derived.Model
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived colimit and change of rings

Extension of scalars on module-valued presheaves is the right source-level model for the inverse
image of a morphism of constant ringed topoi.  This leaf owns that concrete functor, its derived
lift, the underived colimit comparison, and the resulting source-facing derived comparison.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

noncomputable section

universe q u v wB wB' z

namespace CategoryTheory.DerivedColimit.ChangeOfRings

variable {C : Type u} [Category.{v} C]
variable {B : Type wB} {B' : Type wB'} [CommRing B] [CommRing B']

/-- Extension of scalars on module-valued presheaves, obtained by pointwise whiskering. -/
@[stacks 08Q8 "presheaf extension of scalars"]
abbrev presheafExtendScalars (φ : B →+* B') :
    (Cᵒᵖ ⥤ ModuleCat.{max wB' z, wB} B) ⥤
      (Cᵒᵖ ⥤ ModuleCat.{max wB' z, wB'} B') :=
  (Functor.whiskeringRight (Cᵒᵖ) (ModuleCat.{max wB' z, wB} B)
      (ModuleCat.{max wB' z, wB'} B')).obj
    (ModuleCat.extendScalars.{wB, wB', max wB' z} φ)

/-- Extension of scalars commutes with the presheaf colimit over a point. -/
@[stacks 08Q8 "underived colimit change of rings"]
noncomputable def colimitExtendScalarsIso (φ : B →+* B')
    [HasColimitsOfShape Cᵒᵖ (ModuleCat.{max wB' z, wB} B)]
    [HasColimitsOfShape Cᵒᵖ (ModuleCat.{max wB' z, wB'} B')] :
    presheafExtendScalars (C := C) φ ⋙
        (colim : (Cᵒᵖ ⥤ ModuleCat.{max wB' z, wB'} B') ⥤
          ModuleCat.{max wB' z, wB'} B') ≅
      (colim : (Cᵒᵖ ⥤ ModuleCat.{max wB' z, wB} B) ⥤
        ModuleCat.{max wB' z, wB} B) ⋙
        ModuleCat.extendScalars.{wB, wB', max wB' z} φ :=
  (preservesColimitNatIso
    (ModuleCat.extendScalars.{wB, wB', max wB' z} φ)).symm

end CategoryTheory.DerivedColimit.ChangeOfRings
