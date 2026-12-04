/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Adjoined roots, element orders, and ideal operations

This module re-exports polynomial root adjunction, which constructs `R[X]/(f)`
with the class of `X` as a root of `f`. It also re-exports the multiplicative
and additive orders of elements and operations on ideals and submodules,
including ideal multiplication and the action of ideals on submodules.
-/

@[expose] public section

open Polynomial

universe u

namespace AdjoinRoot

end AdjoinRoot

end
