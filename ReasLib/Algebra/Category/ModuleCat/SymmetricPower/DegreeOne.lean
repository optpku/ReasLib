/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower
public import ReasLib.LinearAlgebra.TensorPower.Symmetric.Lift
import Mathlib.Tactic.CrossRefAttribute

/-!
# First symmetric powers in `ModuleCat`

The one-input symmetric tensor power is canonically the original module.  Both
orientations are exposed: `iso₁` follows the Mathlib convention, while
`degreeOneIso` points from a module to its first symmetric power.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

noncomputable section

universe u v

namespace ModuleCat.symmetricPower

variable {R : Type u} [CommRing R]

/-- The canonical map from a module to its first symmetric power. -/
@[stacks 01CF "module as its first symmetric power"]
noncomputable def degreeOne (M : ModuleCat.{max u v} R) :
    M ⟶ M.symmetricPower 1 :=
  ModuleCat.ofHom
    ((MultilinearMap.ofSubsingleton R M (M.symmetricPower 1)
        (0 : SymmetricPower.UFin 1)).symm
      (ModuleCat.symmetricPower.mk (M := M) (n := 1)))

end ModuleCat.symmetricPower
