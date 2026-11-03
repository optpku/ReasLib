/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Epimorphism criteria for adjunctions

This file isolates the epi/reflection part of an adjunction.  It is independent
of sites and topoi, so site-specific applications should import this leaf
instead of re-proving the counit argument.
-/

@[expose] public section

open CategoryTheory

universe vC vD uC uD

namespace CategoryTheory.Adjunction

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {L : C ⥤ D} {R : D ⥤ C}

end CategoryTheory.Adjunction

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

end CategoryTheory.Functor
