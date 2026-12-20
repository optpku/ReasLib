/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.ZMod.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension

/-!
# Derived scalar extension between consecutive prime-power residue rings
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace CategoryTheory.DerivedCategory.IsPerfect

/-- The canonical reduction `ZMod (ℓ ^ (n + 2)) →+* ZMod (ℓ ^ (n + 1))`. -/
abbrev zmodPowStepHom (ℓ n : ℕ) : ZMod (ℓ ^ (n + 2)) →+* ZMod (ℓ ^ (n + 1)) :=
  ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n + 1))) _

end CategoryTheory.DerivedCategory.IsPerfect
