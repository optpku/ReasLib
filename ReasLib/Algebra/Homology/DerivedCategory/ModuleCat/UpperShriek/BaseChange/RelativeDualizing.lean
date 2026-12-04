/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.BaseChange.Perfect

/-!
# Base change imports for relative dualizing complexes

This module re-exports the upper shriek base change setup for perfect ring maps.
The exported material includes scalar extension of polynomial presentations,
Tor independence for flat maps, and results on perfect ring maps and flatness.
-/

@[expose] public section

open CategoryTheory
open ModuleCat
open UpperShriek
open scoped TensorProduct

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.UpperShriek.Presentation

end CategoryTheory.ModuleCat.UpperShriek.Presentation
