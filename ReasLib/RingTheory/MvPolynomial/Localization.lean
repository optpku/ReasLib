/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Localization.Away.Relative

@[expose] public section

/-!
# Coefficient Localizations of Multivariate Polynomial Rings

This leaf owns the canonical comparison between localizing a multivariate
polynomial ring away from a coefficient `C f` and forming multivariate
polynomials over the coefficient localization away from `f`.

The construction is indexed by an arbitrary variable type.  It is independent
of a presentation, a finite-variable model, or a module placed over the
polynomial ring.
-/

universe u v w x

namespace MvPolynomial.Localization

variable {σ : Type u} {A : Type v} [CommRing A]

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Tag `051T`: localizing `MvPolynomial σ A` away from `C f` is canonically
the polynomial ring over `Localization.Away f`. -/
@[stacks 051T "coefficient polynomial away localization"]
noncomputable def awayCAlgEquiv (f : A) :
    Localization.Away (MvPolynomial.C (σ := σ) f) ≃ₐ[MvPolynomial σ A]
      MvPolynomial σ (Localization.Away f) :=
  by
    change Localization (Submonoid.powers (MvPolynomial.C (σ := σ) f)) ≃ₐ[MvPolynomial σ A]
      MvPolynomial σ (Localization.Away f)
    rw [← Submonoid.map_powers]
    exact IsLocalization.algEquiv
      ((Submonoid.powers f).map (MvPolynomial.C : A →+* MvPolynomial σ A))
      (Localization ((Submonoid.powers f).map
        (MvPolynomial.C : A →+* MvPolynomial σ A)))
      (MvPolynomial σ (Localization.Away f))

/-- Tag `051T`: the coefficient-localized polynomial ring is canonically the
localization of `MvPolynomial σ A` away from `C f`.  This is a global instance:
it is the normalized form of Mathlib's `MvPolynomial.isLocalization` instance
under `Submonoid.map_powers`. -/
@[stacks 051T "coefficient polynomial localization property"]
instance isLocalizationAwayC (f : A) :
    IsLocalization (Submonoid.powers (MvPolynomial.C (σ := σ) f))
      (MvPolynomial σ (Localization.Away f)) :=
  by
    simpa only [Submonoid.map_powers] using
      (MvPolynomial.isLocalization (σ := σ) (M := Submonoid.powers f)
        (S := Localization.Away f))

/-- Tag `051T`: the canonical `Localization.Away f`-algebra structure on the
localization of `MvPolynomial σ A` away from `C f`.  It is deliberately scoped rather than
global: the same carrier also has other legitimate scalar presentations. -/
@[reducible, stacks 051T "coefficient polynomial away algebra"]
noncomputable def awayCAlgebra (f : A) :
    Algebra (Localization.Away f)
      (Localization.Away (MvPolynomial.C (σ := σ) f)) :=
  (Localization.awayMapₐ (Algebra.ofId A (MvPolynomial σ A)) f).toAlgebra

variable {B : Type w} [CommRing B] [Algebra A B]

/-- Tag `051T`: a target localizing `B` away from the image of a polynomial
presentation denominator also localizes away from the corresponding
coefficient denominator. -/
@[stacks 051T "localized polynomial presentation localization"]
theorem isLocalizationAway_algebraMap
    (π : MvPolynomial σ A →ₐ[A] B) (f : A) {T : Type x} [CommRing T] [Algebra B T]
    [Algebra A T] [IsScalarTower A B T]
    [IsLocalization.Away (π (MvPolynomial.C (σ := σ) f)) T] :
    IsLocalization.Away (algebraMap A B f) T := by
  rw [← MvPolynomial.algHom_C π f]
  infer_instance

/-- Tag `051T`: the localized polynomial presentation with an arbitrary
chosen target localization away from `π(C f)`. -/
@[stacks 051T "localized polynomial presentation target map"]
noncomputable def presentationAwayToAlgHom
    (π : MvPolynomial σ A →ₐ[A] B) (f : A) {T : Type x} [CommRing T] [Algebra B T]
    [Algebra A T] [IsScalarTower A B T]
    [IsLocalization.Away (π (MvPolynomial.C (σ := σ) f)) T] :
    MvPolynomial σ (Localization.Away f) →ₐ[A] T :=
  (IsLocalization.Away.mapₐ (Localization.Away (MvPolynomial.C (σ := σ) f)) T π
    (MvPolynomial.C (σ := σ) f)).comp
      (AlgHom.restrictScalars A (awayCAlgEquiv (σ := σ) f).symm.toAlgHom)

/-- Tag `051T`: the explicit `Localization.Away f`-action on an arbitrary
target of `presentationAwayToAlgHom`.  The local localization instance below
is a proof-local transport across `π(C f) = algebraMap A B f`. -/
@[reducible, stacks 051T "localized polynomial presentation target algebra"]
noncomputable def presentationAwayToAlgebra
    (π : MvPolynomial σ A →ₐ[A] B) (f : A) {T : Type x} [CommRing T] [Algebra B T]
    [Algebra A T] [IsScalarTower A B T]
    [IsLocalization.Away (π (MvPolynomial.C (σ := σ) f)) T] :
    Algebra (Localization.Away f) T := by
  letI : IsLocalization.Away ((Algebra.ofId A B) f) T := by
    change IsLocalization.Away (algebraMap A B f) T
    exact isLocalizationAway_algebraMap (σ := σ) π f
  exact (IsLocalization.Away.mapₐ (Localization.Away f) T (Algebra.ofId A B) f).toAlgebra

/-- Tag `051T`: the localized polynomial presentation retained as an
`A`-algebra homomorphism.  The ring-hom view is `presentationAway`. -/
@[stacks 051T "localized polynomial presentation algebra map"]
noncomputable def presentationAwayAlgHom
    (π : MvPolynomial σ A →ₐ[A] B) (f : A) :
    MvPolynomial σ (Localization.Away f) →ₐ[A]
      Localization.Away (algebraMap A B f) := by
  -- This proof-local instance is the canonical conversion from the presentation denominator.
  letI : IsLocalization.Away (π (MvPolynomial.C (σ := σ) f))
      (Localization.Away (algebraMap A B f)) := by
    simpa using (inferInstance :
      IsLocalization.Away (algebraMap A B f) (Localization.Away (algebraMap A B f)))
  exact
    (IsLocalization.Away.mapₐ (Localization.Away (MvPolynomial.C (σ := σ) f))
      (Localization.Away (algebraMap A B f)) π (MvPolynomial.C (σ := σ) f)).comp
        (AlgHom.restrictScalars A (awayCAlgEquiv (σ := σ) f).symm.toAlgHom)

/-- Tag `051T`: a polynomial presentation transported to the coefficient-away
chart through `awayCAlgEquiv`. -/
@[stacks 051T "localized polynomial presentation"]
noncomputable def presentationAway
    (π : MvPolynomial σ A →ₐ[A] B) (f : A) :
    MvPolynomial σ (Localization.Away f) →+*
      Localization.Away (algebraMap A B f) :=
  (presentationAwayAlgHom (σ := σ) π f).toRingHom

end MvPolynomial.Localization

/-! The coefficient-away scalar action is canonical but not globally unique:
activate this scope when treating `Localization.Away (C f)` as an
`Localization.Away f`-algebra. -/

section

open scoped MvPolynomial.Localization

variable {σ : Type u} {A : Type v} [CommRing A]
variable (f : A)

attribute [local instance] MvPolynomial.algebraMvPolynomial

#guard_msgs(drop info) in
#synth IsLocalization (Submonoid.powers (MvPolynomial.C (σ := σ) f))
  (MvPolynomial σ (Localization.Away f))

end
