/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.RankOneReflexive.Section
import StacksCheckRecall

/-!
# Lemma 31.29.3

The isomorphism locus and section-power colimit for a rank-one reflexive module.

@stack 0EBN
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed
open AlgebraicGeometry

/- Lemma 31.29.3 (1): For an integral locally Noetherian normal scheme and a coherent rank-one
reflexive `𝒪_X`-module, the locus where a section induces an isomorphism on stalks is open. -/

/- Lemma 31.29.3 (2): In the same setup, if `U` is the open locus where the section induces
stalkwise isomorphisms, then the pushforward of `𝒪_U` is isomorphic to the colimit of the
reflexive section-power diagram. -/

