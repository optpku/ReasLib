/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Split morphisms, pullbacks, and pushouts

This module re-exports Mathlib's results on epimorphisms and monomorphisms,
including split epimorphisms with chosen sections and split monomorphisms with
chosen retractions. It also re-exports the constructions of pullbacks and pushouts
and the maps supplied by their universal properties.
-/

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.SplitEpi

variable {C : Type u} [Category.{v} C]

end CategoryTheory.SplitEpi
