/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import ReasLib.AlgebraicGeometry.Scheme.FieldValuedPoint
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Cancellation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Diagonal
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation

/-!
# Unramified pre-relations

This module gives a geometric-point criterion for an unramified pre-relation to define an
internal equivalence relation.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.PreRelation

/-- If the first projection of a pre-relation is unramified, then its defining morphism is
unramified. -/
theorem unramifiedHomLeft {S : Scheme.{u}} {U : Over S} (P : PreRelation U)
    [Unramified P.t.left] : Unramified P.hom.left := by
  have hComposite : Unramified (P.hom.left ≫ (prod.fst (X := U)).left) := by
    simpa [PreRelation.t] using (inferInstance : Unramified P.t.left)
  exact @AlgebraicGeometry.Unramified.of_comp _ _ _ P.hom.left (prod.fst (X := U)).left
    hComposite

end AlgebraicGeometry.Scheme.PreRelation
