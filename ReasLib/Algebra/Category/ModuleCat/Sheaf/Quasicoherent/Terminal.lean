/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

/-!
# Quasi-coherent sheaves of modules

This module re-exports presentations of sheaves of modules by generators and
relations, including finite presentations. A sheaf is quasi-coherent if its
restrictions to a family of objects covering the terminal sheaf admit such
presentations, with no finiteness requirement.
-/

@[expose] public section

open CategoryTheory Limits

universe u v w

namespace SheafOfModules.IsQuasicoherent

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}
variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

end SheafOfModules.IsQuasicoherent
