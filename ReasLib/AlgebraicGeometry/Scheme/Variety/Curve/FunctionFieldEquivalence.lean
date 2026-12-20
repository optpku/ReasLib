/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Nonconstant
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Dominant.Integral
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Normal
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.Variety.FunctionField
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

/-!
# Curve categories for the function-field correspondence

This module defines the object property of being a normal proper curve over a
field. On the full subcategory cut out by any object property of schemes over
the field, `nonconstantHom` selects the morphisms whose underlying scheme maps
are nonconstant. Together these predicates specify the curves and maps on the
geometric side of the function-field correspondence.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.CurveCategory

/-- The morphism property selecting nonconstant maps between schemes over a field satisfying an object property `P`. -/
def nonconstantHom {k : Type u} [Field k] (P : ObjectProperty (SchemeOverField k)) :
    MorphismProperty P.FullSubcategory :=
  fun _ _ f ↦ f.hom.left.IsNonconstant

/-- The property of being a normal proper curve over `k`. -/
def normalProperProperty (k : Type u) [Field k] : ObjectProperty (SchemeOverField k) :=
  fun X ↦ Curve X ∧ X.left.isNormal ∧ IsProper X.hom

end AlgebraicGeometry.CurveCategory
