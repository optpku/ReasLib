/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ValuativeCriterion.Separated
import StacksCheckRecall

/-!
# Pushing down a valuative lift along a separated morphism

If a valuative square for a separated morphism of algebraic spaces is filled
after an arbitrary field extension of the fraction field, then the original
dotted arrow exists.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace
namespace ValuativeCommSq.Extension

/- Lemma 67.41.4: Let `S` be a scheme. Let `f : X ⟶ Y` be a separated morphism
of algebraic spaces over `S`. Suppose given a diagram as in Definition 67.41.1
with `K ⊂ K'` arbitrary. Then the dotted arrow exists making the diagram
commute. -/

/- A separated morphism of algebraic spaces admits a dotted lift
`Spec(R) ⟶ X` of a valuative square whenever an arbitrary extension of that
square already has a lift. -/

end ValuativeCommSq.Extension
end AlgebraicGeometry.AlgebraicSpace
