/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Finite rank of finite modules over a domain

Over a domain, a finite module has a well-defined natural-number rank, and that same rank appears
in the existence of maps to and from a finite free module with torsion kernel or cokernel, and in
principal localization to a free module.
-/

@[expose] public section

universe u v

namespace Module

variable {R : Type u} {M : Type v}
variable [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] [Module.Finite R M]

end Module
