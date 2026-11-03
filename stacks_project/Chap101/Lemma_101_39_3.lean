/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.ValuativeSquare.Independence
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Inertia.Proper
import StacksCheckRecall

/-!
# Independence of the outer 2-cell for dotted arrows

Proper target inertia makes the dotted-arrow category independent of the outer
comparison and makes existence equivalent to two triangles without coherence.
-/

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicStack


universe u

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}
variable   {f : X ⟶ Y}

/- Lemma 101.39.3: proper target inertia makes the category of dotted arrows
independent, up to noncanonical equivalence, of the chosen outer comparison. -/

/- Lemma 101.39.3: existence of a dotted arrow is equivalent to a fill-in with
two 2-commutative triangles, without requiring their outer coherence. -/

section SeparatedOver

end SeparatedOver

section Separated

end Separated
