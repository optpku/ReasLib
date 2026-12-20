/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/Localization/BaseChange.lean
-/

module

public import Mathlib.RingTheory.Localization.BaseChange
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import ReasLib.RingTheory.Localization.AtPrime.Relative
import ReasLib.Tactic.StacksAttribute

/-! # Localization and tensor products
-/

add_to_stacks 00DK LocalizedModule.equivTensorProduct

@[expose] public section

universe u v w x y

open scoped TensorProduct

namespace LocalizedModule

section TensorBaseChange

open scoped Algebra.TensorProduct.Right

variable {R : Type u} {S : Type v} {R' : Type w} {S' : Type x}
variable [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
variable [Algebra R S] [Algebra R R'] [Algebra S S'] [Algebra R' S']
variable (W : Submonoid (S ⊗[R] R'))
variable [Algebra (S ⊗[R] R') S']
variable [IsScalarTower S (S ⊗[R] R') S']
variable [IsScalarTower R' (S ⊗[R] R') S']
variable [IsLocalization W S']
variable {M : Type y} [AddCommGroup M] [Module R M] [Module S M]
variable [IsScalarTower R S M]

/-- Tensoring an `S`-module with a localization of `S ⊗[R] R'` is the corresponding
localized module over the pushout.  This is the generic bridge used by local flatness criteria. -/
@[stacks 00MQ "tensor product and pushout localization"]
noncomputable def tensorBaseChangeEquiv :
    S' ⊗[S] M ≃ₗ[R'] LocalizedModule W ((S ⊗[R] R') ⊗[S] M) := by
  let e :
      S' ⊗[S ⊗[R] R'] ((S ⊗[R] R') ⊗[S] M) ≃ₗ[S ⊗[R] R'] S' ⊗[S] M :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange S (S ⊗[R] R') S' S' M).restrictScalars
      (S ⊗[R] R')
  let f :
      ((S ⊗[R] R') ⊗[S] M) →ₗ[S ⊗[R] R'] S' ⊗[S] M :=
    e.toLinearMap.comp (TensorProduct.mk (S ⊗[R] R') S' ((S ⊗[R] R') ⊗[S] M) 1)
  -- Local instance justification (defeq pin): expose the named composite as the localization map.
  letI : IsLocalizedModule W f := by
    -- Local instance justification (proof-local temporary data): apply localization invariance
    -- under the linear equivalence `e`.
    have :
        IsLocalizedModule W
          (TensorProduct.mk (S ⊗[R] R') S' ((S ⊗[R] R') ⊗[S] M) 1) :=
      inferInstance
    exact IsLocalizedModule.of_linearEquiv (S := W)
      (f := TensorProduct.mk (S ⊗[R] R') S' ((S ⊗[R] R') ⊗[S] M) 1) e
  exact
    (IsLocalizedModule.linearEquiv W f
      (LocalizedModule.mkLinearMap W ((S ⊗[R] R') ⊗[S] M))).restrictScalars R'

end TensorBaseChange

end LocalizedModule

section

variable {R : Type*} [CommSemiring R] (S : Submonoid R)
  (Rₛ : Type*) [CommSemiring Rₛ] [Algebra R Rₛ] [IsLocalization S Rₛ]
  {M M' N N' P : Type*}
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid M'] [Module R M'] [Module Rₛ M'] [IsScalarTower R Rₛ M']
  [AddCommMonoid N'] [Module R N'] [Module Rₛ N'] [IsScalarTower R Rₛ N']
  [AddCommMonoid P] [Module R P] [Module Rₛ P] [IsScalarTower R Rₛ P]
  (f : M →ₗ[R] M') (g : N →ₗ[R] N') (h : M ⊗[R] N →ₗ[R] P)

/-- The canonical `R`-linear map `M ⊗[R] N → M' ⊗[Rₛ] N'` induced by localization maps
`f : M → M'` and `g : N → N'`, sending `m ⊗ₜ n` to `f m ⊗ₜ g n`. -/
noncomputable def IsLocalization.tensorMap : M ⊗[R] N →ₗ[R] M' ⊗[Rₛ] N' :=
  ((IsLocalization.moduleTensorEquiv S Rₛ M' N').symm.restrictScalars R) ∘ₗ
    TensorProduct.map f g

@[simp]
lemma IsLocalization.tensorMap_tmul (m : M) (n : N) :
    IsLocalization.tensorMap S Rₛ f g (m ⊗ₜ n) = f m ⊗ₜ[Rₛ] g n :=
  rfl

/-- **Stacks 00DL**, the substance: if `M'` and `N'` are localizations of `M` and `N` at `S`,
then `M' ⊗[Rₛ] N'` is a localization of `M ⊗[R] N` at `S`. -/
instance IsLocalization.isLocalizedModule_tensorMap
    [IsLocalizedModule S f] [IsLocalizedModule S g] :
    IsLocalizedModule S (IsLocalization.tensorMap S Rₛ f g) := by
  unfold IsLocalization.tensorMap; infer_instance

/-- **Stacks 00DL.** Localization commutes with tensor product: for any localization `P` of
`M ⊗[R] N` at `S`, there is a canonical `Rₛ`-linear isomorphism `M' ⊗[Rₛ] N' ≃ P`. Taking
`Rₛ = S⁻¹R`, `M' = S⁻¹M`, `N' = S⁻¹N` and `P = S⁻¹(M ⊗_R N)` gives the isomorphism
`S⁻¹M ⊗_{S⁻¹R} S⁻¹N ≅ S⁻¹(M ⊗_R N)` of the Stacks project. -/
@[stacks 00DL, ega "0 1.3.4" "more general"]
noncomputable def IsLocalization.tensorLocalizeEquivTensor
    [IsLocalizedModule S f] [IsLocalizedModule S g] [IsLocalizedModule S h] :
    M' ⊗[Rₛ] N' ≃ₗ[Rₛ] P :=
  LinearEquiv.extendScalarsOfIsLocalization S Rₛ
    (IsLocalizedModule.linearEquiv S (IsLocalization.tensorMap S Rₛ f g) h)

/-- The isomorphism of Stacks 00DL is the canonical one: it sends `f m ⊗ₜ g n` to `h (m ⊗ₜ n)`.
Concretely, `(m/s) ⊗ (n/t) ↦ (m ⊗ n)/(st)`. -/
@[simp]
lemma IsLocalization.tensorLocalizeEquivTensor_tmul
    [IsLocalizedModule S f] [IsLocalizedModule S g] [IsLocalizedModule S h] (m : M) (n : N) :
    IsLocalization.tensorLocalizeEquivTensor S Rₛ f g h (f m ⊗ₜ g n) = h (m ⊗ₜ n) := by
  simpa using! IsLocalizedModule.linearEquiv_apply S
    (IsLocalization.tensorMap S Rₛ f g) h (m ⊗ₜ n)

end

namespace LocalizedModule

variable {R : Type u} [CommSemiring R]
variable {A : Type v} [CommSemiring A] [Algebra R A]

/-- Localizing an `A`-module `X` and then tensoring over `R` with `Q` agrees with localizing
`X ⊗[R] Q`.  This is the right-tensor orientation, with the localized `A`-module as the left
factor. -/
@[stacks 00HT "localization of a right tensor product"]
noncomputable def tensorRightLinearEquiv
    (T : Submonoid A) {X : Type*} [AddCommMonoid X] [Module R X] [Module A X]
    [IsScalarTower R A X] (Q : Type*) [AddCommMonoid Q] [Module R Q] :
    LocalizedModule T X ⊗[R] Q ≃ₗ[A] LocalizedModule T (X ⊗[R] Q) :=
  IsLocalizedModule.linearEquiv T
    (TensorProduct.AlgebraTensorModule.rTensor R Q (LocalizedModule.mkLinearMap T X))
    (LocalizedModule.mkLinearMap T (X ⊗[R] Q))

end LocalizedModule

namespace LocalizedModule.AtPrime

variable {R : Type u} [CommSemiring R]
variable {A : Type v} [CommSemiring A] [Algebra R A]

end LocalizedModule.AtPrime
