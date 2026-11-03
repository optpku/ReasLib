/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Monomorphism
import StacksCheckRecall

/-!
# Characterizations of monomorphisms of algebraic stacks

Monomorphisms of algebraic stacks are characterized by full faithfulness,
their relative diagonal, and a covering by algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids.Hom

/- Lemma 100.8.4: a morphism of algebraic stacks is a monomorphism if and
only if it is fully faithful. -/

/- Lemma 100.8.4: a morphism of algebraic stacks is a monomorphism if and
only if its canonical relative diagonal is an equivalence over the base. -/

/- Lemma 100.8.4: a morphism of algebraic stacks is a monomorphism if and
only if it becomes a monomorphism of algebraic spaces after a surjective,
flat, locally of finite presentation algebraic-space covering. -/

end AlgebraicGeometry.Groupoids.Hom
