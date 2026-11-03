/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower.Epi
public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower.LeftTensor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Right-exact symmetric-power sequences in `ModuleCat`

The canonical short complex is data. Exactness and epimorphicity of its final map are exposed as
separate facts, with a conjunction only as a convenient right-exactness bridge.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace ModuleCat.symmetricPower

variable {R : Type u} [CommRing R]

end ModuleCat.symmetricPower
