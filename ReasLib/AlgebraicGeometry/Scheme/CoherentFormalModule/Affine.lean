/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.InverseSystem.Sequential.FGModuleCat
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# Affine coherent formal module systems

An affine coherent formal module system along an ideal `I` is an inverse system of finite
modules whose stage `n` is killed by `I ^ n`. The transition from stage `n + 1` identifies
its quotient by `I ^ n` with stage `n`.

The module defines the full subcategory of such systems and, over a Noetherian base ring,
takes their inverse limits in the category of modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace CategoryTheory.SequentialInverseSystem

variable {A : Type u} [CommRing A]

/-- A sequential inverse system of finite `A`-modules is an affine coherent formal module system
along `I` if its stage `n` is annihilated by `I ^ n` and its successor map induces a bijection
from the quotient of stage `n + 1` by `I ^ n` onto stage `n`. -/
def IsAffineCoherentFormalModuleSystem (I : Ideal A) :
    ObjectProperty (SequentialInverseSystem (FGModuleCat A)) :=
  fun F ↦
    (∀ n : ℕ,
      I ^ n • (⊤ : Submodule A (F.stageModule n)) = ⊥) ∧
    ∀ n : ℕ,
      ∃ hquot :
          I ^ n • (⊤ : Submodule A (F.stageModule (n + 1))) ≤ (F.stepLinearMap n).ker,
        Function.Bijective
          (Submodule.liftQ
            (I ^ n • (⊤ : Submodule A (F.stageModule (n + 1))))
            (F.stepLinearMap n)
            hquot)

/-- The full category of affine coherent formal module systems along an ideal `I` of `A`. -/
abbrev AffineCoherentFormalModules (A : Type u) [CommRing A] (I : Ideal A) :=
  (IsAffineCoherentFormalModuleSystem I).FullSubcategory

namespace AffineCoherentFormalModules

variable [IsNoetherianRing A]

/-- The inverse limit of the finite-module stages of an affine coherent formal module system. -/
noncomputable abbrev limitModule (F : AffineCoherentFormalModules A I) : ModuleCat A :=
  limit (F.obj ⋙ forget₂ (FGModuleCat A) (ModuleCat A))

end AffineCoherentFormalModules

end CategoryTheory.SequentialInverseSystem
