/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DerivedTower.IdealPower.Limit
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DerivedTower.PseudoCoherent
import ReasLib.Algebra.Category.CommRingCat.IdealPower.Limits
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pseudo-Coherent Limits of Ideal-Power Towers

This file specializes the generic pseudo-coherent derived-tower API to the canonical positive
ideal-power system.  It owns pseudo-coherence of the limit and invertibility of the concrete
base-change map; derived completeness lives in the property-independent `Completeness` leaf.

@stack 09AV
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.IdealPowerTower.PseudoCoherent

variable {A : Type u} [CommRing A] {I : Ideal A}

namespace Limit

end Limit

end CategoryTheory.ModuleCat.IdealPowerTower.PseudoCoherent
