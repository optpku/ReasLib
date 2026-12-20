/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import ReasLib.LinearAlgebra.TensorPower.Symmetric.UFin

/-!
# Symmetric powers in `ModuleCat`

This file bundles finite symmetric tensor powers as objects and functors in the category of
modules.  The finite index is `SymmetricPower.UFin n`, so its universe follows the coefficient
ring without exposing `ULift` in downstream statements.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

noncomputable section

universe u v

namespace ModuleCat

variable {R : Type u} [CommRing R]

/-- The degree-`n` symmetric tensor power of an object of `ModuleCat R`. -/
@[stacks 01CG "symmetric power of a module"]
def symmetricPower (M : ModuleCat.{v} R) (n : ℕ) : ModuleCat.{max u v} R :=
  ModuleCat.of R (Sym[R] (SymmetricPower.UFin n) M)

namespace symmetricPower

/-- The universal pure symmetric tensor in the degree-`n` symmetric power of `M`. -/
@[stacks 01CG "pure symmetric tensor"]
noncomputable def mk {M : ModuleCat.{v} R} {n : ℕ} :
    MultilinearMap R (fun _ : SymmetricPower.UFin n ↦ M) (M.symmetricPower n) :=
  SymmetricPower.tprod R

end symmetricPower

end ModuleCat
