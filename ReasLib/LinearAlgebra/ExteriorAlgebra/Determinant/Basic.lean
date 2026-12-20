/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Determinant submodules

@stack 0FJA

The determinant of a module is modeled as the submodule of its exterior algebra annihilated by
every degree-one generator.  The construction is meaningful for every module; finiteness,
projectivity, and rank belong only in later comparison theorems.
-/

@[expose] public section

noncomputable section

universe u v

namespace Module.Determinant

variable (R : Type u) [CommRing R]
variable (M : Type v) [AddCommGroup M] [Module R M]

/-- Left multiplication by a degree-one generator of the exterior algebra. -/
@[stacks 0FJA "determinant action"]
def action (m : M) : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
  LinearMap.mulLeft R (ExteriorAlgebra.ι R m)

/-- The determinant submodule, consisting of elements annihilated by every degree-one
generator. -/
@[stacks 0FJA "determinant submodule"]
abbrev submodule : Submodule R (ExteriorAlgebra R M) :=
  ⨅ m : M, (action R M m).ker

scoped[Module.Determinant] notation3:max "det[" R "](" M ")" =>
  _root_.Module.Determinant.submodule R M

open scoped Module.Determinant

/-- The canonical inclusion of the determinant submodule into the exterior algebra. -/
@[stacks 0FJA "determinant inclusion"]
abbrev ι : det[R](M) →ₗ[R] ExteriorAlgebra R M :=
  Submodule.subtype det[R](M)

variable {R M}

/-- The canonical lift of a map whose range lies in the determinant submodule. -/
@[stacks 0FJA "lift to the determinant submodule"]
def lift {P : Type*} [AddCommGroup P] [Module R P]
    (f : P →ₗ[R] ExteriorAlgebra R M) (h : LinearMap.range f ≤ det[R](M)) :
    P →ₗ[R] det[R](M) :=
  f.codRestrict det[R](M) fun x => h (LinearMap.mem_range_self f x)

end Module.Determinant

open scoped Module.Determinant
