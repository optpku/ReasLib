/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Order.RelSeries
public import Mathlib.RingTheory.Noetherian.Basic


/-!
# Imports for representations of p-groups

This module re-exports the theory of p-groups and their finite actions, along
with the module structures associated to monoid algebras. It also provides
access to finite series of elements linked by a relation and the basic theory
of Noetherian rings and modules.
-/

@[expose] public section

universe u v w

namespace Module

variable {Λ : Type u} {H : Type v} {M : Type w}

end Module
