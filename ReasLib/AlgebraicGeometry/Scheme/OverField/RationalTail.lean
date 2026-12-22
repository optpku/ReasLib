/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.Component
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Closure
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.OpenComplement
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Union
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.OverField.GlobalSections.Degree
public import ReasLib.AlgebraicGeometry.Scheme.OverField.FiniteSeparableCoproduct
public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.Gorenstein
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Basic
public import ReasLib.AlgebraicGeometry.Scheme.LocalRing.Completion
public import ReasLib.RingTheory.PowerSeries.Multicross
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Shift
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import ReasLib.CategoryTheory.DerivedCategory.Ext.TStructure
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Equiv
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Koszul.PrincipalOpen
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Intrinsic
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Support
public import ReasLib.Algebra.Category.ModuleCat.FiniteFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.ExteriorPower
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.MorphismDifferentials
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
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

open Component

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

end AlgebraicGeometry.SchemeOverField
