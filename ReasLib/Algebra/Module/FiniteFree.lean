/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# Finite Free Module Models

Mathlib presents free modules through finitely supported functions, while many
finite-presentation arguments naturally use ordinary functions on a finite
basis.  This leaf packages the existing linear equivalences as isomorphisms in
`ModuleCat`, together with reindexing by an equivalence of basis types.

The linear equivalence itself remains owned by
`Finsupp.linearEquivFunOnFinite`; this file only supplies the categorical
surface needed by constructions expressed in `ModuleCat`.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace ModuleCat

section FiniteFree

variable {R : Type u} [Ring R]
variable {I J : Type v}

/-- A finite free module in the finitely supported-function model is canonically isomorphic in
`ModuleCat` to the same module in the ordinary function model. -/
noncomputable def finsuppToFunIso [Finite I] :
    ModuleCat.of R (I →₀ R) ≅ ModuleCat.of R (I → R) :=
  (Finsupp.linearEquivFunOnFinite R R I).toModuleIso

/-- A finite free module in the ordinary function model is canonically isomorphic in `ModuleCat`
to the same module in the finitely supported-function model. -/
noncomputable def funToFinsuppIso [Finite I] :
    ModuleCat.of R (I → R) ≅ ModuleCat.of R (I →₀ R) :=
  (finsuppToFunIso (R := R) (I := I)).symm

/-- Reindexing the function-model free module along a basis equivalence.  The orientation of
`e : J ≃ I` sends an `I`-indexed function to the `J`-indexed function `j ↦ f (e j)`. -/
noncomputable def functionReindexIso (e : J ≃ I) :
    ModuleCat.of R (I → R) ≅ ModuleCat.of R (J → R) :=
  (LinearEquiv.funCongrLeft R R e).toModuleIso

/-- Reindex an ordinary-function free module and then pass to the finitely supported model on
the target finite basis.  This is useful when a construction fixes the source basis convention
but its target is expressed using `Finsupp`. -/
noncomputable def functionToFinsuppIsoOfEquiv [Finite J] (e : J ≃ I) :
    ModuleCat.of R (I → R) ≅ ModuleCat.of R (J →₀ R) :=
  functionReindexIso (R := R) e ≪≫ funToFinsuppIso (R := R) (I := J)

/-- The standard finite free module on `Fin n` is unchanged when its function-model basis is
lifted to the universe of the coefficient ring. -/
noncomputable def finFunctionToUliftFunctionIso (n : ℕ) :
    ModuleCat.of R (Fin n → R) ≅ ModuleCat.of R (ULift.{u} (Fin n) → R) :=
  (LinearEquiv.funCongrLeft R R
    (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n)).toModuleIso

/-- The standard finite free module on `Fin n` identifies with the finitely supported free
module indexed by `ULift (Fin n)`. -/
noncomputable def finFunctionToUliftFinsuppIso (n : ℕ) :
    ModuleCat.of R (Fin n → R) ≅ ModuleCat.of R (ULift.{u} (Fin n) →₀ R) :=
  finFunctionToUliftFunctionIso (R := R) n ≪≫
    funToFinsuppIso (R := R) (I := ULift.{u} (Fin n))

end FiniteFree

end ModuleCat
