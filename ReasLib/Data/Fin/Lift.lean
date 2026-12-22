/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/

module

public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Finite indices at a specified universe level

A family over a ring may need its index type in the universe of the
coefficient ring. This affects symmetric powers, polynomial presentations
and Smith bases in the same way.
-/

@[expose] public section

universe u

/-- A finite ordinal in a chosen universe. -/
abbrev Fin.Lift (n : ℕ) : Type u := ULift.{u} (Fin n)

/-- The canonical equivalence between the disjoint union of two universe-lifted finite index
types and the universe-lifted index type of their sum. -/
def Fin.sumLiftEquiv (n m : ℕ) :
    Fin.Lift n ⊕ Fin.Lift m ≃ Fin.Lift (n + m) :=
  (Equiv.sumCongr Equiv.ulift Equiv.ulift).trans
    (finSumFinEquiv.trans Equiv.ulift.symm)
