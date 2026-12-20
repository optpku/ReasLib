/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Functor.OfSequence
public import ReasLib.Algebra.Module.IdealPower.Torsion

/-!
# Sequential Hom systems attached to powers of an ideal

This file is the algebraic, scheme-independent owner of the direct systems
`Hom_R(I^n, M)` and `Hom_R(I^n, M / M_n)`, where `M_n` is the submodule
annihilated by `I^n`.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace Ideal

section HomSystem

variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- The `n`-th module in the ideal-power Hom system, `Hom_R(I^n, M)`. -/
abbrev powerHom (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M] (n : ℕ) :=
  (I ^ n : Ideal R) →ₗ[R] M

/-- The `n`-th ideal-power Hom module viewed as an additive commutative group. -/
noncomputable abbrev powerHomStage (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M]
    (n : ℕ) : AddCommGrpCat :=
  AddCommGrpCat.of (I.powerHom M n)

/-- Restriction along `I^(n + 1) ≤ I^n` in the ideal-power Hom system. -/
noncomputable def powerHomTransition (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M]
    (n : ℕ) : I.powerHomStage M n ⟶ I.powerHomStage M (n + 1) :=
  AddCommGrpCat.ofHom <|
    (LinearMap.lcomp R M (Submodule.inclusion (Ideal.pow_le_pow_right n.le_succ))).toAddMonoidHom

/-- The sequential diagram `n ↦ Hom_R(I^n, M)`. -/
noncomputable def powerHomDiagram (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M] :
    ℕ ⥤ AddCommGrpCat :=
  Functor.ofSequence (fun n ↦ I.powerHomTransition M n)

/-- Postcomposition by a linear map on the `n`-th ideal-power Hom module. -/
noncomputable def powerHomMap (I : Ideal R) {M N : Type v}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (n : ℕ) :
    I.powerHom M n →ₗ[R] I.powerHom N n :=
  LinearMap.compRight R f

/-- The map of additive groups induced by postcomposition on the `n`-th ideal-power Hom module. -/
noncomputable def powerHomStageMap (I : Ideal R) {M N : Type v}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (n : ℕ) :
    I.powerHomStage M n ⟶ I.powerHomStage N n :=
  AddCommGrpCat.ofHom (I.powerHomMap f n).toAddMonoidHom

end HomSystem

section QuotientHomSystem

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- The `n`-th quotient Hom module `Hom_R(I^n, M / M_n)`. -/
abbrev powerQuotientHom (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M] (n : ℕ) :=
  (I ^ n : Ideal R) →ₗ[R] (M ⧸ I.powerAnnihilatedSubmodule M n)

/-- The `n`-th quotient Hom module viewed as an additive commutative group. -/
noncomputable abbrev powerQuotientHomStage (I : Ideal R) (M : Type v)
    [AddCommGroup M] [Module R M] (n : ℕ) : AddCommGrpCat :=
  AddCommGrpCat.of (I.powerQuotientHom M n)

/-- Restriction of a map on `I^n` to the next ideal power `I^(n + 1)`. -/
noncomputable def powerQuotientHomRestriction (I : Ideal R) (n : ℕ) :
    (I ^ (n + 1) : Ideal R) →ₗ[R] (I ^ n : Ideal R) :=
  Submodule.inclusion (Ideal.pow_le_pow_right n.le_succ)

end QuotientHomSystem

end Ideal
