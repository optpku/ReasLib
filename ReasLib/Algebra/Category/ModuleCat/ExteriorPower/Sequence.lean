/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ExteriorPower.Epi
public import ReasLib.Algebra.Category.ModuleCat.ExteriorPower.LeftTensor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Right-exact exterior-power sequences in `ModuleCat`

The canonical short complex is separated from its exactness and epimorphicity properties so each
piece can be reused independently.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace ModuleCat.exteriorPower

variable {R : Type u} [CommRing R]

end ModuleCat.exteriorPower
