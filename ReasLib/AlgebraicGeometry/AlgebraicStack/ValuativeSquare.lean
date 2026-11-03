/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone
public import ReasLib.CategoryTheory.Fibered.Representable.Slice.Map
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic

/-!
# Valuative squares for morphisms of algebraic stacks

A valuative commutative square over a morphism `f : X ⟶ Y` of algebraic stacks
is the solid 2-commutative diagram `Spec(K) ⟶ X`, `Spec(R) ⟶ Y` with vertical
arrow `Spec(K) ⟶ Spec(R)`, where `R` is a valuation ring and `K` is a field of
fractions of `R`. The 2-cell is an isomorphism `j ≫ y ≅ x ≫ f`.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace ValuativeCommSq

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}
variable   {f : X ⟶ Y}

section ofLemmas

variable (R : Type u) [CommRing R] [IsDomain R] [ValuationRing R] (K : Type u)
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable (structureHom : Spec (.of R) ⟶ S)

end ofLemmas

end ValuativeCommSq

end AlgebraicGeometry.AlgebraicStack
