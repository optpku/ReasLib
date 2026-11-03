/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.Scheme.Sites.LisseEtale
import StacksCheckRecall

/-!
# The lisse-étale site is not functorial
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 110.59.1: the lisse-étale site is not functorial, even for morphisms of
schemes. There exist schemes `S`, `T` and a morphism `f : T ⟶ S` such that
lisse-étale base change along `f` is continuous but its induced pullback on
sheaves does not preserve finite limits. -/

