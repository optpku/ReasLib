/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Immersion.Covering
import StacksCheckRecall

/-!
# Testing immersions of algebraic stacks on one fppf covering

For a morphism of algebraic stacks, being an immersion, an open immersion, or
a closed immersion is equivalent to its base change to one surjective, flat,
locally finitely presented algebraic-space covering being an algebraic space
whose projection has the corresponding immersion property.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Groupoids.Hom
open scoped Bicategory

universe u

/- Lemma 100.9.4: A morphism of algebraic stacks is an open immersion
if and only if its base change to a surjective, flat, locally finitely presented
algebraic-space covering is an algebraic space with the same immersion property. -/

/- Lemma 100.9.4: A morphism of algebraic stacks is a closed immersion
if and only if its base change to a surjective, flat, locally finitely presented
algebraic-space covering is an algebraic space with the same immersion property. -/

/- Lemma 100.9.4: A morphism of algebraic stacks is an immersion
if and only if its base change to a surjective, flat, locally finitely presented
algebraic-space covering is an algebraic space with the same immersion property. -/

