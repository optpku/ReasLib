/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Tactic.CrossRefAttribute

/-!
# Change of rings for finitely generated modules

Extension of scalars restricts to finitely generated modules.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace FGModuleCat

variable {R S : Type u} [CommRing R] [CommRing S]

end FGModuleCat
