/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.RelativeIsom.Automorphisms
public import ReasLib.AlgebraicGeometry.AlgebraicStack.RelativeIsom.Group
public import ReasLib.AlgebraicGeometry.AlgebraicStack.RelativeIsom.Construction
import ReasLib.AlgebraicGeometry.AlgebraicStack.Base
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

/- Definition 101.5.3 (1): relative automorphisms of `x : Z ⟶ X`
are the pullback `Z ×_{x, X} I_{X/Y}`. -/

/- Definition 101.5.3 (1): relative automorphisms form a group
algebraic space over `Z` by pulling back composition on relative inertia. -/

/- Definition 101.5.3 (2): the relative isomorphism sheaf associated
to `α : x1 ≫ f ≅ x2 ≫ f` is `(Z ×_X Z) ×_{Z ×_Y Z, Δ^α} Z`. -/

/- Definition 101.5.3 (3): over the identity fibration, relative
automorphisms are written `Isom_X(x, x)`. -/

/- Definition 101.5.3 (3): over the identity fibration, relative
isomorphisms are written `Isom_X(x1, x2)`. -/

/- Definition 101.5.3 (3): for an algebraic-space target, use the
absolute terminology sheaf of automorphisms. -/

/- Definition 101.5.3 (3): for an algebraic-space target, use the
absolute terminology sheaf of isomorphisms. -/

