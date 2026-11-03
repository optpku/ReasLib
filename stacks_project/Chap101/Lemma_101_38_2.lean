/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.SchemeTheoreticImage.FlatCover
import StacksCheckRecall

/-!
# Scheme-theoretic images along surjective flat locally finitely presented morphisms

The scheme-theoretic image of a morphism of algebraic stacks exists if and only
if the image of its composite with a surjective, flat, locally of finite
presentation morphism exists, and in that case the two closed substacks of the
target coincide.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 101.38.2 (1): Let `f : X ⟶ Y` be a morphism of algebraic stacks.
Let `g : W ⟶ X` be a morphism of algebraic stacks which is surjective, flat,
and locally of finite presentation. Then the scheme-theoretic image of `f`
exists if and only if the scheme-theoretic image of `g ≫ f` exists. -/

/- Lemma 101.38.2 (2): Let `f : X ⟶ Y` be a morphism of algebraic stacks.
Let `g : W ⟶ X` be a morphism of algebraic stacks which is surjective, flat,
and locally of finite presentation. If the scheme-theoretic images exist,
then these scheme-theoretic images are the same. -/

/- Factorization through a closed immersion descends along a surjective, flat,
locally finitely presented morphism. -/

/- A scheme-theoretic image factorization is preserved by precomposition with
a surjective, flat, locally finitely presented morphism. -/

end AlgebraicGeometry.AlgebraicStack
