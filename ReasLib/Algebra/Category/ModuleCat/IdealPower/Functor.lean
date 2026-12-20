/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.RingTheory.AdicCompletion.Basic
public import ReasLib.Algebra.Module.IdealPower.Quotient

/-!
# Functorial ideal-power quotients

This module packages exact-power quotients of modules, their transition maps,
and the canonical projection and transition transformations.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe w

namespace Ideal.PowerQuotient

variable {R : Type w} [CommRing R]

/-- The transition map `M / I ^ (n + 1) M ⟶ M / I ^ n M`. -/
def stageStep (I : Ideal R) (M : ModuleCat.{w} R) (n : ℕ) :
    stage I M (n + 1) ⟶ stage I M n :=
  ModuleCat.ofHom (AdicCompletion.transitionMap I M n.le_succ)

/-- The canonical projection of a module onto its exact-power quotient stage. -/
def stageProjection (I : Ideal R) (n : ℕ) (M : ModuleCat.{w} R) :
    M ⟶ stage I M n :=
  ModuleCat.ofHom (Submodule.mkQ (I ^ n • (⊤ : Submodule R M)))

end Ideal.PowerQuotient
