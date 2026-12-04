/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Closure
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Intersection
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.OpenComplement
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Union
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.OverField.GlobalSections.DimensionOne
public import ReasLib.AlgebraicGeometry.Scheme.OverField.GlobalSections.Degree
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Nodal.ClosedSubscheme
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.ArithmeticGenus
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage

/-!
# Attachment and collapse maps for rational tails

For a chosen irreducible component of a scheme over a field, this module
constructs the reduced component, the scheme-theoretic closure of its open
complement, and their scheme-theoretic intersection. Evaluation at a point of
the intersection maps global functions on the component to the residue field
at that point. When evaluation is bijective, `canonicalCollapse` maps the
component to the complementary closure through the spectrum of that residue
field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.RingedSpace.Hom
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField
variable {k : Type u} [Field k]

namespace RationalTail

/-- The ideal sheaf of a selected reduced irreducible component. -/
noncomputable def componentIdeal (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) : X.left.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (X.left.irreducibleComponentClosed Z)

/-- The scheme-theoretic closure ideal of the open complement of a component. -/
noncomputable def complementIdeal (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) : X.left.IdealSheafData :=
  schemeTheoreticClosureIdeal (componentIdeal X Z).openComplement

/-- The scheme-theoretic intersection of a component and the closure of its complement. -/
noncomputable abbrev intersection (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) : Scheme :=
  Scheme.schemeTheoreticIntersection (componentIdeal X Z) (complementIdeal X Z)

/-- The selected component, regarded as a scheme over the base field. -/
noncomputable abbrev componentOver (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) : SchemeOverField k :=
  Over.mk ((componentIdeal X Z).subschemeι ≫ X.hom)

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

/-- Evaluation of component global functions at a point of the intersection. -/
noncomputable def attachmentEvaluation (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) (x : intersection X Z) :
    Γ((componentIdeal X Z).subscheme, ⊤) →+*
      (intersection X Z).residueField x :=
  ((toComponent X Z).residueFieldMap x).hom.comp
    ((componentIdeal X Z).subscheme.Γevaluation ((toComponent X Z) x)).hom

/-- The ring equivalence induced by bijective evaluation at an intersection point. -/
noncomputable def evaluationEquiv (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) (x : intersection X Z)
    (h_eval : Function.Bijective (attachmentEvaluation X Z x)) :
    Γ((componentIdeal X Z).subscheme, ⊤) ≃+* (intersection X Z).residueField x :=
  RingEquiv.ofBijective (attachmentEvaluation X Z x) h_eval

/-- The canonical map from the selected component to the complementary closure. -/
noncomputable def canonicalCollapse (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) (x : intersection X Z)
    (h_eval : Function.Bijective (attachmentEvaluation X Z x)) :
    (componentIdeal X Z).subscheme ⟶ (complementIdeal X Z).subscheme :=
  (componentIdeal X Z).subscheme.toSpecΓ ≫
    Spec.map (CommRingCat.ofHom (evaluationEquiv X Z x h_eval).symm.toRingHom) ≫
    (intersection X Z).fromSpecResidueField x ≫
    toComplement X Z

end RationalTail

open RationalTail

namespace RationalTail

end RationalTail

end AlgebraicGeometry.SchemeOverField
