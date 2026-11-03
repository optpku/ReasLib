/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.IdealPower.Hom

/-!
# Functoriality of ideal-power torsion quotients and Hom systems

This file supplies the maps induced by a linear map on the quotients by
ideal-power annihilated submodules, and packages them into maps of the
quotient Hom direct systems.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace Ideal

variable {R : Type u} [CommRing R]

end Ideal

