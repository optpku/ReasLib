/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Products
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Preservation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pseudo-coherent tensoring and derived sequential limits

This leaf keeps the derived-limit statement independent of a chosen `R lim` notation and of a
chosen product cone.  Its public surface is the presentation-independent proposition
`HomotopyLimit.IsOf`; explicit Milnor presentations remain available through the compatibility
API when a consumer genuinely needs them.
@stack 0D2L
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace CategoryTheory.HomotopyLimit.IsOf

variable {R : Type u} [CommRing R]

end CategoryTheory.HomotopyLimit.IsOf
