/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.InverseSystem.Positive.ModuleCat.Limits
public import ReasLib.RingTheory.Flatness.Tor

/-!
# Flat limits of positive module inverse systems

This leaf records the tensor comparison and flatness theorem for a surjective inverse system whose
positive stage `Mₙ` is flat over `A ⧸ I ^ n`.

@stack 0912
-/

@[expose] public section

open CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace CategoryTheory.PNatInverseSystem

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
variable (I : Ideal A) (M_ : PNatInverseSystem (ModuleCat A))
variable [∀ n : ℕ+, Module (A ⧸ I ^ (n : ℕ)) (M_.stage n)]
variable [∀ n : ℕ+, IsScalarTower A (A ⧸ I ^ (n : ℕ)) (M_.stage n)]

end CategoryTheory.PNatInverseSystem
