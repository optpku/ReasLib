/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Closure
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.OpenComplement
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Union
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ClosedImmersion.Complement
public import ReasLib.AlgebraicGeometry.Scheme.OverField

/-!
# A reduced component and the closure of its complement

A rational tail and a rational bridge use the same two closed subschemes. Their
attachment is the intersection defined by the sum of the ideal sheaves. Its two
inclusions are induced by the two lattice inequalities. The description via
the complement of the image agrees with the description via ideal support.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

/-- Removing a closed subscheme removes precisely the support of its ideal. -/
theorem Scheme.IdealSheafData.closedImmersionComplement_subschemeι
    {Y : Scheme.{u}} (J : Y.IdealSheafData) :
    closedImmersionComplement J.subschemeι = J.openComplement := by
  apply TopologicalSpace.Opens.ext
  change (Set.range J.subschemeι)ᶜ = (J.support : Set Y)ᶜ
  rw [J.range_subschemeι]

namespace Scheme.Hom

/-- An irreducible component of a scheme over a field, viewed as a scheme over `k`. -/
def irreducibleComponentOver {k : Type u} [Field k] (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) : SchemeOverField k :=
  Over.mk (X.left.irreducibleComponentSubschemeι Z ≫ X.hom)

/-- The structure morphism of `irreducibleComponentOver X Z` is the component
immersion followed by the structure morphism of `X`. -/
theorem irreducibleComponentOver_hom {k : Type u} [Field k] (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) :
    (irreducibleComponentOver X Z).hom =
      X.left.irreducibleComponentSubschemeι Z ≫ X.hom := rfl

end Scheme.Hom

namespace SchemeOverField.Component

variable {k : Type u} [Field k]

/-- The ideal sheaf of a selected reduced irreducible component. -/
noncomputable def componentIdeal (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) : X.left.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (X.left.irreducibleComponentClosed Z)

/-- The open complement of the reduced component. -/
def complement (X : SchemeOverField k) (Z : irreducibleComponents X.left) : X.left.Opens :=
  (componentIdeal X Z).openComplement

/-- The scheme-theoretic closure ideal of the open complement of a component. -/
noncomputable def complementIdeal (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) : X.left.IdealSheafData :=
  schemeTheoreticClosureIdeal (complement X Z)

/-- The scheme-theoretic intersection of a component and the closure of its complement. -/
noncomputable abbrev intersection (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) : Scheme :=
  Scheme.schemeTheoreticIntersection (componentIdeal X Z) (complementIdeal X Z)

/-- The closure of the open complement, regarded as a scheme over the base field. -/
noncomputable abbrev complementOver (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) : SchemeOverField k :=
  Over.mk ((complementIdeal X Z).subschemeι ≫ X.hom)

/-- The canonical map from the intersection into the selected component. -/
noncomputable abbrev toComponent (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) :
    intersection X Z ⟶ (componentIdeal X Z).subscheme :=
  Scheme.IdealSheafData.inclusion (le_sup_left : componentIdeal X Z ≤
    componentIdeal X Z ⊔ complementIdeal X Z)

/-- The canonical map from the intersection into the complementary closure. -/
noncomputable abbrev toComplement (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) :
    intersection X Z ⟶ (complementIdeal X Z).subscheme :=
  Scheme.IdealSheafData.inclusion (le_sup_right : complementIdeal X Z ≤
    componentIdeal X Z ⊔ complementIdeal X Z)

/-- The scheme-theoretic intersection, regarded as a scheme over the base field. -/
noncomputable abbrev intersectionOver (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) : SchemeOverField k :=
  Over.mk (toComponent X Z ≫ (componentIdeal X Z).subschemeι ≫ X.hom)

/-- The two standard descriptions of the open complementary to a component coincide. -/
theorem closedImmersionComplement_eq (X : SchemeOverField k) (Z : irreducibleComponents X.left) :
    closedImmersionComplement (X.left.irreducibleComponentSubschemeι Z) = complement X Z :=
  (componentIdeal X Z).closedImmersionComplement_subschemeι

end SchemeOverField.Component

end AlgebraicGeometry
