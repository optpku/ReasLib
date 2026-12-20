/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Elements
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import ReasLib.RingTheory.AdicCompletion.AtPrime
public import ReasLib.RingTheory.Completion.LocalRing
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Factorization
public import ReasLib.RingTheory.AdicCompletion.Noetherian
public import ReasLib.AlgebraicGeometry.GroupoidsOver.FormalObject.Basic

/-!
# Open-closed coproducts and characteristic groupoids

For a Noetherian ring `Λ` and a maximal ideal `m`, the coproduct of the
punctured spectrum `Spec(Λ) \ {m}` with `Spec(C)` folds to `Spec(Λ)`. The
associated characteristic groupoid and the canonical formal object over the
completed local ring `Λ_m^∧` are constructed from a finite-type factorization
`Λ → C → Λ_m^∧`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open FiberedCategoryOver
open AlgebraicGeometry.GroupoidsOver.Factorization
open IsLocalRing PrimeSpectrum
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.ApproximateVersalNecessity

variable {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ]

/-- The open complement `U = Spec(Λ) \ {m}` of a closed maximal point. -/
def puncturedOpen (m : MaximalSpectrum Λ) :
    (Spec (CommRingCat.of Λ)).Opens :=
  ⟨({m.toPrimeSpectrum} : Set (Spec (CommRingCat.of Λ)))ᶜ,
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal m.toPrimeSpectrum).2
      m.isMaximal).isOpen_compl⟩

/-- A prime lies in `puncturedOpen m` if and only if it is not the closed
point `m`. -/
theorem mem_puncturedOpen_iff_ne_closedPoint (m : MaximalSpectrum Λ)
    (p : PrimeSpectrum Λ) :
    p ∈ puncturedOpen m ↔ p ≠ m.toPrimeSpectrum := by
  rfl

/-- The coproduct scheme `S' = U ⨿ Spec(C)`. -/
def coproduct (m : MaximalSpectrum Λ) (C : Type u) [CommRing C] :
    Scheme.{u} :=
  (puncturedOpen m).toScheme ⨿ Spec (CommRingCat.of C)

/-- The fold `S' ⟶ Spec(Λ)` of the open immersion `U ⟶ Spec(Λ)` and
`Spec(C) ⟶ Spec(Λ)`. -/
def coproductToS (m : MaximalSpectrum Λ) (C : Type u) [CommRing C]
    [Algebra Λ C] :
    coproduct m C ⟶ Spec (CommRingCat.of Λ) :=
  coprod.desc (puncturedOpen m).ι
    (Spec.map (CommRingCat.ofHom (algebraMap Λ C)))

/-- The left summand of `coproductToS` is the open immersion of
`puncturedOpen m`. -/
theorem coproductToS_inl (m : MaximalSpectrum Λ) (C : Type u) [CommRing C]
    [Algebra Λ C] :
    coprod.inl ≫ coproductToS m C = (puncturedOpen m).ι := by
  exact coprod.inl_desc _ _

/-- The right summand of `coproductToS` is `Spec` of the structure map
`Λ → C`. -/
theorem coproductToS_inr (m : MaximalSpectrum Λ) (C : Type u) [CommRing C]
    [Algebra Λ C] :
    coprod.inr ≫ coproductToS m C =
      Spec.map (CommRingCat.ofHom (algebraMap Λ C)) := by
  exact coprod.inr_desc _ _

/-- The residue morphism `Spec(κ(Λ_m^∧)) ⟶ Spec(Λ)` is locally of finite type. -/
theorem completedLocalRing_residue_locallyOfFiniteType (m : MaximalSpectrum Λ) :
    LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom
          (Ideal.Quotient.mk
            (maximalIdeal (CompletedLocalRing m.toPrimeSpectrum)))) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap Λ (CompletedLocalRing m.toPrimeSpectrum)))) := by
  letI : m.toPrimeSpectrum.asIdeal.IsMaximal := m.isMaximal
  let A := Localization.AtPrime m.toPrimeSpectrum.asIdeal
  let R := CompletedLocalRing m.toPrimeSpectrum
  have hA : Function.Surjective (algebraMap Λ (ResidueField A)) :=
    Ideal.algebraMap_residueField_surjective m.toPrimeSpectrum.asIdeal
  have hR : Function.Surjective (ResidueField.map (algebraMap A R)) :=
    (AdicCompletion.residueField_map_bijective A).2
  have hcomp : (ResidueField.map (algebraMap A R)).comp
      (algebraMap Λ (ResidueField A)) = (residue R).comp (algebraMap Λ R) := by
    ext a
    change ResidueField.map (algebraMap A R) (residue A (algebraMap Λ A a)) =
      residue R (algebraMap Λ R a)
    rw [ResidueField.map_residue, IsScalarTower.algebraMap_apply Λ A R]
  have hsurj : Function.Surjective ((residue R).comp (algebraMap Λ R)) := by
    rw [← hcomp]
    exact hR.comp hA
  rw [← Spec.map_comp]
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
  exact RingHom.FiniteType.of_surjective _ hsurj

variable {C : Type u} [CommRing C] [Algebra Λ C] [Algebra.FiniteType Λ C]

end AlgebraicGeometry.GroupoidsOver.ApproximateVersalNecessity
