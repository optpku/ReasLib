/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pushout.Thickening
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pushout.StructureSheaf
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.PushoutAlongThickening
open CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 81.6.2 (1): a thickening and an affine morphism of algebraic spaces over a
scheme `S` have a pushout in the category of algebraic spaces over `S`. -/

/- Lemma 81.6.2 (2): the canonical morphism from the target of the affine morphism
to the pushout is a thickening. -/

/- Lemma 81.6.2 (3): on the identified small étale sites, the structure sheaf of the
pushout is the fibre product of `𝒪_Y` and `f'_* 𝒪_{X'}` over `f_* 𝒪_X`. -/

