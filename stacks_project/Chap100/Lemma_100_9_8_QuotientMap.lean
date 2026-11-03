/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Composition
public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Presheaf
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Cartesian
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification
public import stacks_project.Chap94.Definition_94_16_5_Quotient
public import stacks_project.Chap94.Theorem_94_17_3
public import stacks_project.Chap100.Lemma_100_9_8_Restrict
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Immersion

/-!
# Quotient-stack morphisms induced by morphisms of groupoids

A morphism `f : Hom G H` of groupoids in algebraic spaces induces a morphism of
Chap94 prestacks `[U /ₚ R] ⟶ [U' /ₚ R']`. Composing with stackification of the
target and lifting through stackification of the source produces the canonical
1-morphism `[f] : [U / R] ⟶ [U' / R']`. Restricting along a subspace yields
`restrictQuotientHom G Z : [Z / R_Z] ⟶ [U / R]`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.GroupoidAlgebraicSpace
open FiberedCategoryOver.Groupoids
open Functor Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

namespace Hom

/- The functor of Chap94 groupoid-valued points induced by a morphism of groupoids. -/

/- On objects, `presheafMap` applies the object map of `f` to functor-of-points. -/

/- The strong transformation of co-Grothendieck pseudofunctors associated to `presheafMap`. -/

/- The total functor of co-Grothendieck projections induced by `presheafMap`. -/

/- The 1-morphism `[U /ₚ R] ⟶ [U' /ₚ R']` of prestacks induced by a morphism of
groupoids. -/

/- The cartesian based functor underlying `preQuotientMap`. -/

/- The composite `[U /ₚ R] ⟶ [U' / R']` of `preQuotientMapCartesian` with stackification of
the target. -/

/- The selected stackification lift of `preQuotientToQuotient` through `[U /ₚ R] ⟶ [U / R]`. -/

/- The canonical 1-morphism `[f] : [U / R] ⟶ [U' / R']` of Chap94 quotient stacks induced by
a morphism of groupoids in algebraic spaces. -/

/- `quotientStackHom` is the groupoid-fibred morphism associated to the selected
stackification lift of `preQuotientToQuotient`. -/

/- The characterizing invertible 2-cell of the stackification universal property:
precomposing `[f]` with `[U /ₚ R] ⟶ [U / R]` recovers `preQuotientToQuotient`. -/

end Hom

/- The morphism `[Z / R_Z] ⟶ [U / R]` of quotient stacks induced by restriction to a
locally closed subspace. -/

/- `restrictQuotientHom` is `quotientStackHom` of `restrictHom`. -/

/- The quotient stack of the restriction of a smooth groupoid to an invariant locally closed
subspace is an algebraic stack. -/

/- The quotient stack of the restriction of a smooth groupoid to an invariant open subspace
is an algebraic stack. -/

end AlgebraicGeometry.GroupoidAlgebraicSpace
