/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.FixedInterior
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions

/-!
# Localization of compactifications
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Compactification

/-- The full subcategory of schemes over `S` which admit a compactification. -/
abbrev CompactifiableOver (S : Scheme.{u}) :=
  ObjectProperty.FullSubcategory (fun X : Over S ↦ Nonempty (Of S X))

/-- Regard a compactification as a fixed-interior compactification of its open part. -/
def toOf (S : Scheme.{u}) (P : Compactification S) : Of S ((openPart S).obj P) :=
  ⟨Under.mk P.obj.hom,
    { isOpenImmersion := P.property.isOpenImmersion
      quasiCompact := P.property.quasiCompact
      isProper := P.property.isProper }⟩

/-- The functor sending a compactification to its open part over `S`. -/
def toCompactifiable (S : Scheme.{u}) : Compactification S ⥤ CompactifiableOver S :=
  ObjectProperty.lift (fun X : Over S ↦ Nonempty (Of S X))
    (openPart S) (fun P ↦ ⟨toOf S P⟩)

end AlgebraicGeometry.Scheme.Compactification
