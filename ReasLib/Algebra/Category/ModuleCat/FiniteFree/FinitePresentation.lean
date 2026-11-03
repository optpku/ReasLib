/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FiniteFree
public import ReasLib.Algebra.Category.ModuleCat.FinitePresentation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite-free modules are finitely presented

This bridge is separated from the basic finite-free object property so consumers that only need
freeness and finiteness do not import the filtered-colimit presentation API.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace CategoryTheory.ModuleCat

variable (R : Type u) [Ring R]

end CategoryTheory.ModuleCat
