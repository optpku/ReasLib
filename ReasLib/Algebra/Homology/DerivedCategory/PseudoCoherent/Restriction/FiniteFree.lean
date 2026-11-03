/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Module
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Model
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Restriction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite-free models after restriction of scalars

This file provides bounded-above finite-free models for derived modules that become
pseudo-coherent after restricting scalars along a finite-free algebra.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace CategoryTheory.DerivedCategory.IsPseudoCoherent

variable {A B : Type u} [CommRing A] [Ring B] [Algebra A B]
variable [Module.Free A B] [Module.Finite A B]

end CategoryTheory.DerivedCategory.IsPseudoCoherent
