/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Associated.Adjunction
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The affine tilde adjunction

This leaf records the canonical adjunction between affine tilde sheaves and global sections.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.tilde

variable {R : CommRingCat.{u}} {M : ModuleCat R} {F : (Spec R).Modules}

end AlgebraicGeometry.tilde
