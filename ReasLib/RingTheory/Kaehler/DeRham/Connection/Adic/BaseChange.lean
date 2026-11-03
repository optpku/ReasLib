/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.Envelope.Smooth
public import ReasLib.RingTheory.DividedPowers.Envelope.Coordinates
public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers.AdicCompletion.Comparison
public import ReasLib.RingTheory.Kaehler.DeRham.Connection.Adic.QuasiNilpotent
public import Mathlib.LinearAlgebra.TensorProduct.Tower

@[expose] public section

noncomputable section

set_option backward.privateInPublic true

open CategoryTheory KaehlerDifferential.DeRham DPPolynomial.DeRham
open scoped TensorProduct

universe u

namespace Connection.Adic

section DifferentialMaps

variable {A D D' : Type u} [CommRing A] [CommRing D] [CommRing D']
variable (fD : A →+* D) (fD' : A →+* D')
variable {JD : Ideal D} {JD' : Ideal D'} (γD : DividedPowers JD) (γD' : DividedPowers JD')
variable (φ : D →+* D') (hA : φ.comp fD = fD') (hDP : γD.IsDPMorphism γD' φ)

/-- The Kähler comparison followed by the target divided-power quotient, with scalars restricted along the given homomorphism. -/
private def formsKaehlerMap :
    -- Local instance justification (noncanonical choice): relative Kähler differentials use the specified source base map.
    letI := fD.toAlgebra
    KaehlerDifferential A D →ₗ[D]
      (ModuleCat.restrictScalars φ).obj (ModuleCat.of D' (dividedPowerDifferential fD' γD')) :=
  -- Local instance justification (noncanonical choice): relative Kähler differentials use the specified source base map.
  letI := fD.toAlgebra
  -- Local instance justification (noncanonical choice): relative Kähler differentials use the specified target base map.
  letI := fD'.toAlgebra
  -- Local instance justification (noncanonical choice): the specified comparison homomorphism selects the source action on the target ring.
  letI := φ.toAlgebra
  -- Local instance justification (defeq pin): the Kähler comparison requires the tower determined by the base-map compatibility equation.
  letI : IsScalarTower A D D' := IsScalarTower.of_algebraMap_eq' hA.symm
  let native := KaehlerDifferential.map A A D D'
  let quotient := (dividedPowerRelations fD' γD').mkQ
  { toFun := fun ω ↦ quotient (native ω)
    map_add' := fun x y ↦ (congrArg quotient (native.map_add x y)).trans (quotient.map_add _ _)
    map_smul' := fun r ω ↦ (congrArg quotient (native.map_smul r ω)).trans (quotient.map_smul _ _) }

end DifferentialMaps

section ScalarExtension

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

/-- The scalar action selected by a specified extension homomorphism. -/
@[implicit_reducible] def scalarExtensionAlgebra : Algebra R S := f.toAlgebra

/-- Extension of scalars of a bundled module along a specified ring homomorphism. -/
def scalarExtensionTensor (M : ModuleCat.{u} R) : ModuleCat.{u} S :=
  (ModuleCat.extendScalars f).obj M

/-- The principal-adic completed extension of scalars. -/
def completedScalarExtension (p : ℕ) (M : ModuleCat.{u} R) : ModuleCat.{u} S :=
  ModuleCat.of S (AdicCompletion (Ideal.span {(p : S)}) (scalarExtensionTensor f M))

/-- A linear coefficient homomorphism induces the tensor-product extension homomorphism. -/
def scalarExtensionTensorMap {M N : ModuleCat.{u} R} (g : M ⟶ N) :
    scalarExtensionTensor f M ⟶ scalarExtensionTensor f N :=
  (ModuleCat.extendScalars f).map g

/-- Completion of the tensor-product extension homomorphism. -/
def completedScalarExtensionMap (p : ℕ) {M N : ModuleCat.{u} R} (g : M ⟶ N) :
    completedScalarExtension f p M ⟶ completedScalarExtension f p N :=
  ModuleCat.ofHom (AdicCompletion.map (Ideal.span {(p : S)}) (scalarExtensionTensorMap f g).hom)

end ScalarExtension

section Connections

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
variable (fB : A →+* B) (fC : A →+* C)
variable {JB : Ideal B} {JC : Ideal C} (δ : DividedPowers JB) (ε : DividedPowers JC)
variable (p : ℕ) [Fact p.Prime] [Algebra (Int.LocalizationAtPrime p) A]
variable (hB : IsNilpotent (p : B ⧸ JB)) (hC : IsNilpotent (p : C ⧸ JC))
variable (δhat : DividedPowers (Ideal.map (algebraMap B (completedRingB B p)) JB))
variable (εhat : DividedPowers (Ideal.map (algebraMap C (completedRingB C p)) JC))
variable (hδhat : δ.IsDPMorphism δhat (algebraMap B (completedRingB B p)))
variable (hεhat : ε.IsDPMorphism εhat (algebraMap C (completedRingB C p)))
variable (φ : completedRingB B p →+* completedRingB C p)
variable (hA : φ.comp ((algebraMap B (completedRingB B p)).comp fB) =
  (algebraMap C (completedRingB C p)).comp fC)
variable (hDP : δhat.IsDPMorphism εhat φ)

/-- Inclusion of coefficients in the tensor-product extension as a semilinear homomorphism. -/
private def coefficientInclude (M : ModuleCat.{u} (completedRingB B p)) :
    M →ₛₗ[φ] scalarExtensionTensor φ M :=
  let unit := ((ModuleCat.extendRestrictScalarsAdj φ).unit.app M).hom
  { __ := unit.toAddMonoidHom
    map_smul' := unit.map_smul }

/-- Inclusion of coefficients in the completed extension as a semilinear homomorphism. -/
private def completedCoefficientInclude (M : ModuleCat.{u} (completedRingB B p)) :
    M →ₛₗ[φ] completedScalarExtension φ p M :=
  (AdicCompletion.of (Ideal.span {(p : completedRingB C p)})
    (scalarExtensionTensor φ M)).comp (coefficientInclude p φ M)

variable (M : ModuleCat.{u} (completedRingB B p))

variable {N : ModuleCat.{u} (completedRingB B p)}

end Connections

section Coherence

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
variable (f : R →+* S) (g : S →+* T) (p : ℕ) (M : ModuleCat.{u} R)

/-- Inclusion of the inner scalar tensor into the direct scalar tensor. -/
private def assocInner : scalarExtensionTensor f M →+
    scalarExtensionTensor (g.comp f) M :=
  (((ModuleCat.extendScalarsComp f g).inv.app M).hom.toAddMonoidHom).comp
    (((ModuleCat.extendRestrictScalarsAdj g).unit.app (scalarExtensionTensor f M)).hom.toAddMonoidHom)

/-- The direct scalar extension maps into the iterated one by the actual inner completion map. -/
private def assocInverse :
    completedScalarExtension (g.comp f) p M →ₗ[T]
      completedScalarExtension g p (completedScalarExtension f p M) :=
  (AdicCompletion.map (Ideal.span {(p : T)})
    (((ModuleCat.extendScalars g).map
      (ModuleCat.ofHom (AdicCompletion.of (Ideal.span {(p : S)}) (scalarExtensionTensor f M)))).hom.comp
      ((ModuleCat.extendScalarsComp f g).hom.app M).hom)).restrictScalars T

/-- Identity scalar extension followed by completion is the completion of the original module. -/
private def idForward : completedScalarExtension (RingHom.id R) p M →ₗ[R]
    AdicCompletion (Ideal.span {(p : R)}) M :=
  (AdicCompletion.map (Ideal.span {(p : R)}) ((ModuleCat.extendScalarsId R).hom.app M).hom).restrictScalars R

/-- The inverse identity scalar extension inserts the unit tensor before completion. -/
private def idInverse : M →ₗ[R] completedScalarExtension (RingHom.id R) p M :=
  (AdicCompletion.of (Ideal.span {(p : R)}) _).comp
    ((ModuleCat.extendScalarsId R).inv.app M).hom

end Coherence

end Connection.Adic

variable {A : Type u} [CommRing A] (p : ℕ) [Fact (Nat.Prime p)]
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable (I : Ideal A) (γ : DividedPowers I)
variable {C : Type u} [CommRing C] [Algebra A C]
variable {P' : Type u} [CommRing P'] [Algebra A P']
variable (π' : P' →ₐ[A] C)
variable (hπ' : Function.Surjective π')
variable (J' : Ideal P')
variable (hJ' : J' = RingHom.ker π'.toRingHom)
variable (hIC : Ideal.map (algebraMap A C) I = (⊥ : Ideal C))
variable (hpnil : IsNilpotent (p : C))
variable (hIJ' : Ideal.map (algebraMap A P') I ≤ J')
variable (E' : DividedPowerEnvelope I γ (algebraMap A P') J' hIJ')

namespace DividedPowerEnvelope.PolynomialRetract

variable [Algebra.Smooth A P']

end DividedPowerEnvelope.PolynomialRetract
