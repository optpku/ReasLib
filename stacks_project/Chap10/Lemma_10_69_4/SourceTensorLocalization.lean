/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap10.Lemma_10_69_4.QuotientPolynomialLocalization
import StacksCheckRecall

@[expose] public section

/-!
Source tensor and localization support for Lemma 10.69.4.

The local `Algebra` and `Module` declarations below are definitional pins to the named quotient
structures `localizedOfListQuotientAlgebra`, `localizedOfListQuotientTargetModule`, and
`localizedOfListQuotientTargetSourceModule`. Registering these presentations globally would
introduce instance diamonds.

@stack 061Q
-/

universe u v

open RingTheory
open scoped TensorProduct

-- Local declaration justification (instance diamond): the polynomial algebra action is selected
-- only for the explicit coefficient-localization maps below and is not promoted globally.
attribute [local instance] MvPolynomial.algebraMvPolynomial

section

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]

namespace RingTheory.Sequence

omit [IsNoetherianRing R] [Module.Finite R M] in
/-- Helper for Chap10 Lemma 10 69 4: for modules over an `R`-algebra `A`, fixing the left
factor gives the canonical `R`-linear map into the tensor product over `A`. -/
noncomputable def tensorProductBaseChangeRightMap
    {R A X Y : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid X] [AddCommMonoid Y] [Module R X] [Module R Y]
    [Module A X] [Module A Y] [IsScalarTower R A X] [IsScalarTower R A Y]
    (x : X) : Y →ₗ[R] X ⊗[A] Y :=
  { toFun := fun y ↦ x ⊗ₜ[A] y
    map_add' := by
      intro y₁ y₂
      -- Additivity is the right additivity relation in the tensor product over `A`.
      rw [TensorProduct.tmul_add]
    map_smul' := by
      intro r y
      -- Convert the restricted `R`-action to the `A`-action and use the tensor balancing
      -- relation to move it to the left factor.
      calc
        x ⊗ₜ[A] (r • y) = x ⊗ₜ[A] ((algebraMap R A r) • y) := by
          rw [algebraMap_smul]
        _ = ((algebraMap R A r) • x) ⊗ₜ[A] y := by
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        _ = r • (x ⊗ₜ[A] y) := by
          rw [algebraMap_smul]
          rfl }

omit [IsNoetherianRing R] [Module.Finite R M] in
/-- Helper for Chap10 Lemma 10 69 4: the canonical base-change pairing
`X → Y → X ⊗[A] Y` is `R`-bilinear. -/
noncomputable def tensorProductBaseChangeBilinear
    {R A X Y : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid X] [AddCommMonoid Y] [Module R X] [Module R Y]
    [Module A X] [Module A Y] [IsScalarTower R A X] [IsScalarTower R A Y] :
    X →ₗ[R] (Y →ₗ[R] X ⊗[A] Y) :=
  { toFun := fun x ↦
      tensorProductBaseChangeRightMap (R := R) (A := A) (X := X) (Y := Y) x
    map_add' := by
      intro x₁ x₂
      apply LinearMap.ext
      intro y
      -- Pointwise, this is the left additivity relation in the tensor product over `A`.
      simpa [tensorProductBaseChangeRightMap] using
        (TensorProduct.add_tmul (R := A) x₁ x₂ y)
    map_smul' := by
      intro r x
      apply LinearMap.ext
      intro y
      -- Pointwise, restricted `R`-scalars are `A`-scalars on the left tensor factor.
      dsimp [tensorProductBaseChangeRightMap]
      calc
        (r • x) ⊗ₜ[A] y = ((algebraMap R A r) • x) ⊗ₜ[A] y := by
          rw [algebraMap_smul]
        _ = r • (x ⊗ₜ[A] y) := by
          rw [algebraMap_smul, TensorProduct.smul_tmul'] }

omit [IsNoetherianRing R] [Module.Finite R M] in
/-- Helper for Chap10 Lemma 10 69 4: the canonical `R`-linear map from a tensor product over
`R` to the tensor product over an `R`-algebra `A`. -/
noncomputable def tensorProductBaseChangeMap
    {R A X Y : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid X] [AddCommMonoid Y] [Module R X] [Module R Y]
    [Module A X] [Module A Y] [IsScalarTower R A X] [IsScalarTower R A Y] :
    X ⊗[R] Y →ₗ[R] X ⊗[A] Y :=
  TensorProduct.lift
    (tensorProductBaseChangeBilinear (R := R) (A := A) (X := X) (Y := Y))

omit [IsNoetherianRing R] [Module.Finite R M] in
/-- Helper for Chap10 Lemma 10 69 4: the target quotient module used after localizing
`M / Ideal.ofList xs • ⊤`. -/
abbrev localizedOfListQuotientTarget (xs : List R) (S : Submonoid R) : Type (max u v) :=
  (LocalizedModule S M) ⧸
    (Ideal.ofList (xs.map (algebraMap R (Localization S))) • ⊤ :
      Submodule (Localization S) (LocalizedModule S M))

omit [IsNoetherianRing R] [Module.Finite R M] in
/-- Helper for Chap10 Lemma 10 69 4: the canonical `R / Ideal.ofList xs`-algebra structure on
the localized quotient ring `(Localization S) / Ideal.ofList (xs.map ...)`. -/
noncomputable abbrev localizedOfListQuotientAlgebra
    (xs : List R) (S : Submonoid R) :
    Algebra (R ⧸ Ideal.ofList xs)
      ((Localization S) ⧸ Ideal.ofList (xs.map (algebraMap R (Localization S)))) :=
  let J : Ideal R := Ideal.ofList xs
  let Qloc : Type u := Localization (Algebra.algebraMapSubmonoid (R ⧸ J) S)
  let eCoeff := localized_ofList_quotientRing_ringEquiv (R := R) xs S
  (eCoeff.toRingHom.comp (algebraMap (R ⧸ J) Qloc)).toAlgebra

omit [IsNoetherianRing R] [Module.Finite R M] in
/-- Helper for Chap10 Lemma 10 69 4: the canonical renaming equivalence changes polynomial
variables from `Fin xs.length` to the length of the localized list. -/
noncomputable def localizedOfListPolynomialRenameEquiv
    (xs : List R) (S : Submonoid R) :
    MvPolynomial (Fin xs.length)
        ((Localization S) ⧸ Ideal.ofList (xs.map (algebraMap R (Localization S)))) ≃ₗ[
      ((Localization S) ⧸ Ideal.ofList (xs.map (algebraMap R (Localization S))))]
      MvPolynomial (Fin (xs.map (algebraMap R (Localization S))).length)
        ((Localization S) ⧸ Ideal.ofList (xs.map (algebraMap R (Localization S)))) :=
  (MvPolynomial.renameEquiv
    ((Localization S) ⧸ Ideal.ofList (xs.map (algebraMap R (Localization S))))
    (finCongr (List.length_map (as := xs) (algebraMap R (Localization S))).symm)).toLinearEquiv

omit [IsNoetherianRing R] [Module.Finite R M] in
/-- Helper for Chap10 Lemma 10 69 4: the coefficient-localization polynomial map followed by the
canonical variable rename. -/
noncomputable def localizedOfListRenamedPolynomialMap
    (xs : List R) (S : Submonoid R) :
    let J : Ideal R := Ideal.ofList xs
    let JS : Ideal (Localization S) := Ideal.ofList (xs.map (algebraMap R (Localization S)))
    let Q : Type u := R ⧸ J
    let Qs : Type u := (Localization S) ⧸ JS
    letI : Algebra Q Qs := localizedOfListQuotientAlgebra (R := R) xs S
    MvPolynomial (Fin xs.length) Q →ₗ[Q]
      MvPolynomial (Fin (xs.map (algebraMap R (Localization S))).length) Qs :=
  let J : Ideal R := Ideal.ofList xs
  let JS : Ideal (Localization S) := Ideal.ofList (xs.map (algebraMap R (Localization S)))
  let Q : Type u := R ⧸ J
  let Qs : Type u := (Localization S) ⧸ JS
  letI : Algebra Q Qs := localizedOfListQuotientAlgebra (R := R) xs S
  letI : Module Q Qs := Algebra.toModule
  let eFin : Fin xs.length ≃ Fin (xs.map (algebraMap R (Localization S))).length :=
    finCongr (List.length_map (as := xs) (algebraMap R (Localization S))).symm
  let fCoeff : MvPolynomial (Fin xs.length) Q →ₐ[Q] MvPolynomial (Fin xs.length) Qs :=
    MvPolynomial.mapAlgHom (σ := Fin xs.length) (Algebra.ofId Q Qs)
  let fRename :
      MvPolynomial (Fin xs.length) Qs →ₐ[Q]
        MvPolynomial (Fin (xs.map (algebraMap R (Localization S))).length) Qs :=
    (MvPolynomial.renameEquiv Qs eFin).restrictScalars Q
  (fRename.comp fCoeff).toLinearMap

end RingTheory.Sequence

end

@[stacks 061Q "tensor base-change right map"]
#check @RingTheory.Sequence.tensorProductBaseChangeRightMap
@[stacks 061Q "tensor base-change bilinear map"]
#check @RingTheory.Sequence.tensorProductBaseChangeBilinear
@[stacks 061Q "tensor base-change map"]
#check @RingTheory.Sequence.tensorProductBaseChangeMap

@[stacks 061Q "localized quotient target"]
#check @RingTheory.Sequence.localizedOfListQuotientTarget
@[stacks 061Q "localized quotient algebra"]
#check @RingTheory.Sequence.localizedOfListQuotientAlgebra

@[stacks 061Q "localized polynomial rename equivalence"]
#check @RingTheory.Sequence.localizedOfListPolynomialRenameEquiv

@[stacks 061Q "localized renamed polynomial map"]
#check @RingTheory.Sequence.localizedOfListRenamedPolynomialMap

