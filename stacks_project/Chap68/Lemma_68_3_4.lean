/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiberDegree.Descent
import StacksCheckRecall

/-!
# Descent of universally bounded fibres

Universally bounded fibres of a morphism from a scheme to an algebraic space
descend along a representable morphism of algebraic spaces whose image of
points contains the image of the given morphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 68.3.4: Let `S` be a scheme. Let `g : Y ⟶ X` be a representable morphism of
algebraic spaces over `S`. Let `f : U ⟶ X` be a morphism from a scheme towards `X`.
Let `f' : U ×_X Y ⟶ Y` be the base change of `f`. If
`Set.range (Points.map f) ⊆ Set.range (Points.map g)` and `f'` has universally
bounded fibres, then `f` has universally bounded fibres.

Representability of `g` makes the represented pullback `hg.pullback f` a scheme
over `S`, so the hypothesis applies to `hg.fst f : ofOver (hg.pullback f) ⟶ Y`. -/

/- A fixed numerical bound on fibre degrees of the represented base change
`hg.fst f` also bounds the fibre degrees of `f`, under the image-inclusion
hypothesis `Set.range (Points.map f) ⊆ Set.range (Points.map g)`. -/

/- Universal fibre boundedness of the scheme-apex projection `πY` implies the same
for `f`, when `πY` and `πU` exhibit a pullback square and
`Set.range (Points.map f) ⊆ Set.range (Points.map g)`. -/

end AlgebraicGeometry.AlgebraicSpace
