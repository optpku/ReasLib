/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Pushforward
public import stacks_project.Chap108.Lemma_108_5_4_Map

/-!
# Affine quasi-finite pushforward on the Grothendieck Quot functor
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 108.5.4: affine quasi-finite pushforward induces a morphism of the
proper-support Quot functors for separated, finitely presented algebraic spaces. -/

