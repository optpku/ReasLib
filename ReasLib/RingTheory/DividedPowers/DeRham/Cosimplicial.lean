/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.MvPolynomial.TensorPower
public import ReasLib.RingTheory.DividedPowers.Envelope
public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers
public import ReasLib.Algebra.Category.ModuleCat.Cosimplicial.AdicCompletion
public import ReasLib.Algebra.Category.ModuleCat.Cosimplicial.Homotopy
public import ReasLib.Algebra.Category.ModuleCat.Cosimplicial.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorPower
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SymmetricPower
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Completed divided-power envelopes and cosimplicial reindexing

Given a polynomial algebra map to an algebra `C`, each tensor power of the
polynomial algebra maps to `C` by applying the same map on every factor. This
module takes divided-power envelopes of the kernels of these maps and defines
their `p`-adic completions as algebras over the base, together with the ideals
induced by the envelope ideals.

Reindexing along a simplex map respects the base divided powers and sends the
source kernel into the target envelope ideal. With divided powers on the
induced ideals, the module also defines the relative divided-power differentials
of the completed algebras, degree by degree.
-/

@[expose] public section

open CategoryTheory Opposite KaehlerDifferential.DeRham

noncomputable section

universe u

variable {A : Type u} [CommRing A]
variable (p : ℕ) [pPrime : Fact (Nat.Prime p)]
variable [baseLocal : Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable (I : Ideal A) (γ : DividedPowers I)
variable {C : Type u} [CommRing C] [Algebra A C]
variable {ι : Type u} (π : MvPolynomial ι A →ₐ[A] C)
variable (hπ : Function.Surjective π)
variable (hIC : Ideal.map (algebraMap A C) I = (⊥ : Ideal C))
variable (hpnil : IsNilpotent (p : C))
variable (J : (n : ℕ) → Ideal (MvPolynomial.TensorPower.carrier A ι n))
variable (hJ : ∀ n, J n = RingHom.ker (MvPolynomial.TensorPower.diagonal A ι π n).toRingHom)
variable (hIJ : ∀ n, Ideal.map (algebraMap A (MvPolynomial.TensorPower.carrier A ι n)) I ≤ J n)
variable (E : (n : ℕ) →
    DividedPowerEnvelope I γ (algebraMap A (MvPolynomial.TensorPower.carrier A ι n)) (J n) (hIJ n))

namespace Crystalline

/-- The base map into the principal-adic completion of an envelope. -/
def dnBaseMap (n : ℕ) :
    A →+* AdicCompletion (Ideal.span {(p : (E n).D)}) (E n).D :=
  (algebraMap (E n).D (AdicCompletion (Ideal.span {(p : (E n).D)}) (E n).D)).comp
    ((E n).toD.comp (algebraMap A (MvPolynomial.TensorPower.carrier A ι n)))

/-- The principal-adic completion of an envelope as an algebra over the base. -/
def dn (n : ℕ) : CommAlgCat.{u} A :=
  @CommAlgCat.of A _ (AdicCompletion (Ideal.span {(p : (E n).D)}) (E n).D) _
    (dnBaseMap p I γ J hIJ E n).toAlgebra

/-- The ideal in a completed envelope induced by the envelope ideal. -/
def dnIdeal (n : ℕ) : Ideal (dn p I γ J hIJ E n) :=
  Ideal.map (algebraMap (E n).D (AdicCompletion (Ideal.span {(p : (E n).D)}) (E n).D)) (E n).D.ideal

variable (γbar : (n : ℕ) → DividedPowers (dnIdeal p I γ J hIJ E n))

/-- Tensor reindexing respects the base divided powers of the target envelope. -/
theorem reindex_base {n m : SimplexCategory} (σ : n ⟶ m) :
    DividedPowers.IsDPMorphism γ (E m.len).D.dividedPowers
      (((E m.len).toD.comp
        (MvPolynomial.TensorPower.reindex A ι n.len m.len (SimplexCategory.Hom.toOrderHom σ)).toRingHom).comp
          (algebraMap A (MvPolynomial.TensorPower.carrier A ι n.len))) := by
  have hbase :
      (((E m.len).toD.comp
        (MvPolynomial.TensorPower.reindex A ι n.len m.len
          (SimplexCategory.Hom.toOrderHom σ)).toRingHom).comp
        (algebraMap A (MvPolynomial.TensorPower.carrier A ι n.len))) =
      (E m.len).base.toRingHom := by
    ext a
    exact (congrArg (E m.len).toD
      ((MvPolynomial.TensorPower.reindex A ι n.len m.len
        (SimplexCategory.Hom.toOrderHom σ)).commutes a)).trans
      (RingHom.congr_fun (E m.len).base_toD a).symm
  rw [hbase]
  exact (E m.len).base.isDPMorphism

include hJ in
/-- Tensor reindexing sends the presentation kernel into the target envelope ideal. -/
theorem reindex_ideal {n m : SimplexCategory} (σ : n ⟶ m) :
    Ideal.map ((E m.len).toD.comp
      (MvPolynomial.TensorPower.reindex A ι n.len m.len (SimplexCategory.Hom.toOrderHom σ)).toRingHom)
      (J n.len) ≤ (E m.len).D.ideal := by
  classical
  have hslot {R : Type u} [CommRing R] [Algebra A R] (r : ℕ)
      (f : Fin (r + 1) → MvPolynomial ι A →ₐ[A] R)
      (j : Fin (r + 1)) (x : MvPolynomial ι A) :
      MvPolynomial.TensorPower.liftSlots A ι r f
        (MvPolynomial.TensorPower.slot A ι r j x) = f j x := by
    change PiTensorProduct.lift (MvPolynomial.TensorPower.liftMap A ι r f)
      (PiTensorProduct.tprod A (Pi.mulSingle j x)) = f j x
    rw [PiTensorProduct.lift.tprod]
    change (∏ k, f k ((Pi.mulSingle j x : Fin (r + 1) → MvPolynomial ι A) k)) = f j x
    rw [Finset.prod_eq_single j]
    · simp
    · intro k _ hkj
      simp [Pi.mulSingle, hkj]
    · simp
  have hdiagonal :
      (MvPolynomial.TensorPower.diagonal A ι π m.len).comp
          (MvPolynomial.TensorPower.reindex A ι n.len m.len
            (SimplexCategory.Hom.toOrderHom σ)) =
        MvPolynomial.TensorPower.diagonal A ι π n.len := by
    apply PiTensorProduct.algHom_ext
    intro j
    apply AlgHom.ext
    intro x
    change MvPolynomial.TensorPower.diagonal A ι π m.len
        (MvPolynomial.TensorPower.reindex A ι n.len m.len
          (SimplexCategory.Hom.toOrderHom σ) (MvPolynomial.TensorPower.slot A ι n.len j x)) =
      MvPolynomial.TensorPower.diagonal A ι π n.len (MvPolynomial.TensorPower.slot A ι n.len j x)
    simp only [MvPolynomial.TensorPower.diagonal, MvPolynomial.TensorPower.reindex, hslot]
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  have hx0 : MvPolynomial.TensorPower.diagonal A ι π n.len x = 0 := by
    simpa [hJ n.len] using hx
  have hreindex : MvPolynomial.TensorPower.reindex A ι n.len m.len
      (SimplexCategory.Hom.toOrderHom σ) x ∈ J m.len := by
    rw [hJ m.len, RingHom.mem_ker]
    exact (DFunLike.congr_fun hdiagonal x).trans hx0
  exact (E m.len).ideal_map (Ideal.mem_map_of_mem (E m.len).toD hreindex)

variable (hγbar : ∀ n, DividedPowers.IsDPMorphism (E n).D.dividedPowers (γbar n)
  (algebraMap (E n).D (AdicCompletion (Ideal.span {(p : (E n).D)}) (E n).D)))

/-- The uncompleted relative divided-power differential module in one degree. -/
def omegaModule (degree : ℕ) :
    ModuleCat.{u}
      (dn p I γ J hIJ E degree) :=
  ModuleCat.of
    (AdicCompletion (Ideal.span {(p : (E degree).D)}) (E degree).D)
    (dividedPowerDifferential
      (dnBaseMap p I γ J hIJ E degree) (γbar degree))

omit pPrime baseLocal in
/-- The differential module is the quotient by the relative divided-power relations. -/
theorem omegaModule_eq (degree : ℕ) :
    omegaModule p I γ J hIJ E γbar degree =
      ModuleCat.of
        (AdicCompletion (Ideal.span {(p : (E degree).D)}) (E degree).D)
        (dividedPowerDifferential
          (dnBaseMap p I γ J hIJ E degree) (γbar degree)) := rfl

end Crystalline

variable (γbar : (n : ℕ) → DividedPowers (Crystalline.dnIdeal p I γ J hIJ E n))

