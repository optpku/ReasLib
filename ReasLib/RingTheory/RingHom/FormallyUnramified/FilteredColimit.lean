/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.RingTheory.RingHom.Unramified
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Formal unramifiedness and filtered colimits

This leaf makes formal unramifiedness available to the generic filtered-
colimit machinery for morphism properties, then exposes direct `Under`
category interfaces for a chosen colimit cocone and the canonical colimit.

@stack 07QE
-/

@[expose] public section

open CategoryTheory MorphismProperty Limits
open CategoryTheory.Under
open CommRingCat
open CommRingCat.Hom

universe u v

namespace RingHom.FormallyUnramified

end RingHom.FormallyUnramified
