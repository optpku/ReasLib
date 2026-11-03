/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.KernelPair.Quotient
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Comparison

/-!
# Points of a kernel-pair groupoid

A space-representable 1-morphism `f : U ⟶ X` into an algebraic stack has a
kernel-pair groupoid `(U, R, s, t, c)`. The induced pair map `|R| → |U| × |U|`
has image an equivalence relation on `|U|` whenever `f` is surjective, and then `|X|` is the quotient of `|U|` by that
relation. The canonical morphism `fCan : [U / R] ⟶ X` is used only as a
comparison; `[U / R]` is not assumed to be an algebraic stack, and `fCan` is not
assumed to be an isomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {X U : GroupoidsOver S} (f : U ⟶ X) 

end AlgebraicGeometry.AlgebraicStack
