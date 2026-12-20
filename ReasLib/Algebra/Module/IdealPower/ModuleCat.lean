/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Functor.OfSequence
public import ReasLib.Algebra.Module.IdealPower.Hom

/-!
# Module-category ideal-power Hom systems

This leaf upgrades the additive direct systems from `IdealPower.Hom` to
`ModuleCat` when the coefficient ring is a commutative ring.  The additive
systems remain the semiring-general core; this leaf is the stronger interface
for linear and categorical applications.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace Ideal

section HomSystem

variable {R : Type u} [CommRing R]

/-- The `n`-th ideal-power Hom module as an object of `ModuleCat R`. -/
noncomputable abbrev powerHomModuleStage (I : Ideal R) (M : Type v) [AddCommGroup M]
    [Module R M] (n : ℕ) : ModuleCat.{max u v} R :=
  ModuleCat.of R (I.powerHom M n)

/-- Restriction along `I^(n + 1) ≤ I^n` as a morphism of `R`-modules. -/
noncomputable def powerHomModuleTransition (I : Ideal R) (M : Type v) [AddCommGroup M]
    [Module R M] (n : ℕ) :
    I.powerHomModuleStage M n ⟶ I.powerHomModuleStage M (n + 1) :=
  ModuleCat.ofHom
    (LinearMap.lcomp R M (Submodule.inclusion (Ideal.pow_le_pow_right n.le_succ)))

/-- The `ModuleCat R` sequential diagram `n ↦ Hom_R(I^n, M)`. -/
noncomputable def powerHomModuleDiagram (I : Ideal R) (M : Type v) [AddCommGroup M]
    [Module R M] : ℕ ⥤ ModuleCat.{max u v} R :=
  Functor.ofSequence (fun n ↦ I.powerHomModuleTransition M n)

/-- Postcomposition by a linear map as a morphism between ideal-power Hom module stages. -/
noncomputable def powerHomModuleStageMap (I : Ideal R) {M N : Type v}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (n : ℕ) :
    I.powerHomModuleStage M n ⟶ I.powerHomModuleStage N n :=
  ModuleCat.ofHom (I.powerHomMap f n)

end HomSystem

section QuotientHomSystem

variable {R : Type u} [CommRing R]

/-- The `n`-th quotient ideal-power Hom module as an object of `ModuleCat R`. -/
noncomputable abbrev powerQuotientHomModuleStage (I : Ideal R) (M : Type v) [AddCommGroup M]
    [Module R M] (n : ℕ) : ModuleCat.{max u v} R :=
  ModuleCat.of R (I.powerQuotientHom M n)

end QuotientHomSystem

end Ideal
