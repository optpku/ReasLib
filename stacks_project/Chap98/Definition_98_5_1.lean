/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.RimSchlessinger
public import stacks_project.Chap98.Definition_98_5_1_SpecLocalArtinian
public import stacks_project.Chap98.Definition_98_5_1_Comparison
public import stacks_project.Chap94.Definition_94_12_1_Representable
import StacksCheckRecall

/-!
# The Rim-Schlessinger condition for categories fibred in groupoids

Restriction along local Artinian finite-type closed-immersion pushouts induces
an equivalence of fibre categories.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor Limits
open AlgebraicGeometry.GroupoidsOver
open scoped CategoricalPullback

universe u

/- Definition 98.5.1: the Rim-Schlessinger condition for a category fibred in
groupoids over a locally Noetherian scheme. -/

