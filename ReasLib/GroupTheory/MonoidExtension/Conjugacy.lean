/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.GroupAction.Quotient
public import ReasLib.GroupTheory.MonoidExtension.Nat

/-!
# Centralizer cardinalities and conjugacy-class counting
-/

@[expose] public section

noncomputable section

universe u v w

namespace NatMonoidExtension

variable {G : Type v} {Γ : Type w} [Group G] [Monoid Γ] (S : NatMonoidExtension G Γ)

variable {E : Type w} [Group E] (T : GroupExtension G E (Multiplicative ℤ))

end NatMonoidExtension
