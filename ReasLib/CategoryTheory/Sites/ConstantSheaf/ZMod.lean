/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.Data.ZMod.Basic
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Torsion

/-!
# Constant sheaves of integers modulo a natural number

The constant additive sheaf with coefficients in `ULift (ZMod n)` is obtained by
sheafifying the constant presheaf, with the coefficient universe independent of the site.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- The constant additive sheaf of integers modulo `n` on a site. -/
noncomputable abbrev constantZModSheaf (J : GrothendieckTopology C)
    [HasWeakSheafify J AddCommGrpCat.{w}] (n : ℕ) : Sheaf J AddCommGrpCat.{w} :=
  (constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} (ZMod n)))

end CategoryTheory
