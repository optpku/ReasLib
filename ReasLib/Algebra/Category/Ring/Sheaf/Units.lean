/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.Ring.Sheaf
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Units of a Sheaf of Commutative Rings

This file constructs the sheaf of units of a commutative-ring-valued sheaf on
an arbitrary site, together with its underlying units subsheaf and additive
abelian-sheaf view.  It is independent of module sheaves and of any particular
geometric category.
-/

open CategoryTheory Limits Opposite

noncomputable section

universe u v w

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace UnitsInternal

/-- The commutative-group-valued presheaf of objectwise units of a commutative ring sheaf. -/
private noncomputable abbrev unitsPresheaf
    (𝒪 : Sheaf J CommRingCat.{w}) :
    Cᵒᵖ ⥤ CommGrpCat.{w} :=
  𝒪.1 ⋙ forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units

end UnitsInternal

section UnderlyingTypes

variable [h𝒪 : J.HasSheafCompose (CategoryTheory.forget CommRingCat.{max u v})]

namespace UnitsInternal

/-- The underlying type-valued sheaf of a commutative ring sheaf. -/
private noncomputable abbrev underlyingCommRingSheaf
    (𝒪 : Sheaf J CommRingCat.{max u v}) :
    Sheaf J (Type (max u v)) :=
  (sheafCompose J (CategoryTheory.forget CommRingCat.{max u v})).obj 𝒪

/-- Each section of a commutative-ring sheaf has its canonical commutative-ring structure on the underlying section type. -/
-- Local instance justification (defeq pin): `sheafCompose` forgets the bundled commutative-ring structure, so objectwise unit predicates need the canonical structure carried by `𝒪` exposed on the definitionally equal underlying type.
private local instance underlyingCommRingSheaf_commRing
    (𝒪 : Sheaf J CommRingCat.{max u v}) (U : Cᵒᵖ) :
    CommRing ((underlyingCommRingSheaf 𝒪).1.obj U) :=
  inferInstanceAs (CommRing (𝒪.1.obj U))

end UnitsInternal

namespace UnitsInternal

end UnitsInternal

end UnderlyingTypes

namespace UnitsInternal

end UnitsInternal

end CategoryTheory.Sheaf

namespace SheafOfModules.RingedSite

/- Lean surface notation retained for the ringed-site units API. -/
scoped[RingedSiteUnits] postfix:max "⁎" =>
  _root_.CategoryTheory.Sheaf.unitsSheaf

end SheafOfModules.RingedSite
