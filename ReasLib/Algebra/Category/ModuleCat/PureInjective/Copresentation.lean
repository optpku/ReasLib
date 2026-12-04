/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.CharacterModule.Evaluation
public import ReasLib.Algebra.Category.ModuleCat.Pure

/-!
# Imports for pure injective copresentations

This module brings together character-module evaluation into the double character module
and the definitions of pure injective and pure projective modules.
-/

@[expose] public section

open CategoryTheory

universe u v

variable {R : Type u} [CommRing R]

