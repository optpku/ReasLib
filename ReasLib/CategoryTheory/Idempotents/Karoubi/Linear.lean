/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# Karoubi envelopes and linear categories

This module re-exports the Karoubi envelope and the basic theory of linear categories.
The Karoubi envelope adjoins splittings of idempotent endomorphisms by treating pairs
of an object and an idempotent endomorphism as objects. In an `R`-linear category,
each morphism group is an `R`-module and composition is `R`-linear in each variable.
-/

@[expose] public section

open CategoryTheory

universe w v u

namespace CategoryTheory.Idempotents.Karoubi

variable {R : Type w} [Semiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
variable {P Q : Karoubi C}

end CategoryTheory.Idempotents.Karoubi
