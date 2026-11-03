/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.RingTheory.Henselian
public import ReasLib.Algebra.Category.ModuleCat.FiniteProjective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite projective modules over henselian pairs

Reduction modulo a henselian ideal induces a functor between the finite-projective module
categories and a bijection on their isomorphism classes.  The functor is the canonical scalar
extension functor restricted by `ObjectProperty.lift`; only its preservation and henselian
comparison laws are deferred.

@stack 0D4A
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

variable {R : Type u} [CommRing R]

variable (I : Ideal R) [HenselianRing R I]

