/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Coherent.Neighborhood
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules

universe u

/- Lemma 69.12.6 (1): a coherent module on a locally Noetherian algebraic space which vanishes
at a geometric stalk vanishes on some open neighbourhood of the image point. -/

/- Lemma 69.12.6 (2): a morphism of coherent modules on a locally Noetherian algebraic space
which is injective at a geometric stalk is a monomorphism on some open neighbourhood. -/

/- Lemma 69.12.6 (3): a morphism of coherent modules on a locally Noetherian algebraic space
which is surjective at a geometric stalk is an epimorphism on some open neighbourhood. -/

/- Lemma 69.12.6 (4): a morphism of coherent modules on a locally Noetherian algebraic space
which is bijective at a geometric stalk is an isomorphism on some open neighbourhood. -/

