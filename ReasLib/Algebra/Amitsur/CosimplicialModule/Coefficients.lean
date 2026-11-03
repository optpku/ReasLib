/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import ReasLib.Algebra.Amitsur.CosimplicialModule

/-!
# Coefficients for the Amitsur cosimplicial module

An `R`-module extends degreewise to the rings in the Amitsur cosimplicial
algebra. The resulting modules and their scalar-extension maps form a module
over the varying Amitsur rings.
-/

@[expose] public section

noncomputable section

open CategoryTheory ModuleCat Opposite
open scoped ChangeOfRings TensorProduct

universe u

namespace Algebra.Amitsur

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

end Algebra.Amitsur
