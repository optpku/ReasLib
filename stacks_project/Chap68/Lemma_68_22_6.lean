/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.FiniteComponents
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Birational.Etale
import StacksCheckRecall

/-!
# Étale affine localization of birational morphisms of algebraic spaces

A birational morphism of decent algebraic spaces with finitely many irreducible
components remains birational after base change along an étale morphism from an
affine scheme, and the fibre product inherits decency and finitely many
irreducible components.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- An affine étale chart over a decent algebraic space with
finitely many irreducible components has finitely many irreducible components. -/

/- Lemma 68.22.6 (1): Let `S` be a scheme. Let `f : X ⟶ Y` be a birational
morphism of algebraic spaces over `S` which are decent and have finitely many
irreducible components. If `g : ofOver V ⟶ Y` is étale with `V` affine, then
the fibre product `pullback f g` is decent. The canonical instance below gives
this conclusion with `Z = ofOver V`, whose decency is supplied by
`AlgebraicGeometry.AlgebraicSpace.instIsDecent_ofOver`. -/

/- Lemma 68.22.6 (2): Let `S` be a scheme. Let `f : X ⟶ Y` be a birational
morphism of algebraic spaces over `S` which are decent and have finitely many
irreducible components. If `g : ofOver V ⟶ Y` is étale with `V` affine, then
the fibre product `pullback f g` has finitely many irreducible components. -/

/- Lemma 68.22.6 (3): Let `S` be a scheme. Let `f : X ⟶ Y` be a birational
morphism of algebraic spaces over `S` which are decent and have finitely many
irreducible components. If `g : ofOver V ⟶ Y` is étale with `V` affine, then
`pullback.snd f g : pullback f g ⟶ ofOver V` is birational. -/

end AlgebraicGeometry.AlgebraicSpace
