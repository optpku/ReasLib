/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Curve.Nonconstant
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Normal
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.Variety.FunctionField
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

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
