/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.MvPolynomial.TensorPower
public import ReasLib.RingTheory.AdicCompletion.Nat
public import ReasLib.RingTheory.DividedPowers.Envelope.Completion
public import ReasLib.RingTheory.DividedPowers.CrystallineCompletion
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Slot maps into envelopes of tensor powers

For a polynomial presentation `P → C`, each slot map from `P` to the tensor power of
`P` recovers the presentation after composition with the diagonal map to `C`.
Consequently the composite from `P` to the divided-power envelope of the diagonal
kernel sends the presentation kernel into the distinguished ideal. On the base ring
this composite agrees with the envelope's base morphism and preserves divided powers.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits DividedPowers DividedPowers.PAdic CompletedCris

namespace DividedPowerEnvelope.TensorPower

/-- The slot map `P → D(n)` preserves divided powers after composing with the envelope of the
tensor-power presentation. -/
private theorem slot_toEnvelope_isDPMorphism
    {A : Type u} [CommRing A] {I : Ideal A} (γ : DividedPowers I) {ι : Type u} {n : ℕ}
    {Jn : Ideal (MvPolynomial.TensorPower.carrier A ι n)}
    {hIJn : Ideal.map (algebraMap A (MvPolynomial.TensorPower.carrier A ι n)) I ≤ Jn}
    (En : DividedPowerEnvelope I γ (algebraMap A (MvPolynomial.TensorPower.carrier A ι n)) Jn hIJn)
    (j : Fin (n + 1)) :
    DividedPowers.IsDPMorphism γ En.D.dividedPowers
      ((En.toD.comp (MvPolynomial.TensorPower.slot A ι n j).toRingHom).comp
        (algebraMap A (MvPolynomial ι A))) := by
  have hbase :
      ((En.toD.comp (MvPolynomial.TensorPower.slot A ι n j).toRingHom).comp
        (algebraMap A (MvPolynomial ι A))) = En.base.toRingHom := by
    ext a
    exact (congrArg En.toD ((MvPolynomial.TensorPower.slot A ι n j).commutes a)).trans
      (RingHom.congr_fun En.base_toD a).symm
  rw [hbase]
  exact En.base.isDPMorphism

/-- The slot map sends the kernel of the polynomial presentation into the envelope ideal of `D(n)`. -/
private theorem slot_toEnvelope_ideal
    {A C : Type u} [CommRing A] [CommRing C] [Algebra A C] {I : Ideal A}
    (γ : DividedPowers I) {ι : Type u} (π : MvPolynomial ι A →ₐ[A] C) {n : ℕ}
    {Jn : Ideal (MvPolynomial.TensorPower.carrier A ι n)}
    (hJn : Jn = RingHom.ker (MvPolynomial.TensorPower.diagonal A ι π n).toRingHom)
    {hIJn : Ideal.map (algebraMap A (MvPolynomial.TensorPower.carrier A ι n)) I ≤ Jn}
    (En : DividedPowerEnvelope I γ (algebraMap A (MvPolynomial.TensorPower.carrier A ι n)) Jn hIJn)
    {J : Ideal (MvPolynomial ι A)} (hJ : J = RingHom.ker π.toRingHom) (j : Fin (n + 1)) :
    Ideal.map (En.toD.comp (MvPolynomial.TensorPower.slot A ι n j).toRingHom) J ≤ En.D.ideal := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro polynomial hpolynomial
  have hpolynomial_kernel : π polynomial = 0 := by
    simpa [hJ] using hpolynomial
  have hslot : MvPolynomial.TensorPower.slot A ι n j polynomial ∈ Jn := by
    rw [hJn, RingHom.mem_ker]
    have hdiagonal : MvPolynomial.TensorPower.diagonal A ι π n
        (MvPolynomial.TensorPower.slot A ι n j polynomial) = π polynomial := by
      classical
      change PiTensorProduct.lift (MvPolynomial.TensorPower.liftMap A ι n (fun _ ↦ π))
        (PiTensorProduct.tprod A (Pi.mulSingle j polynomial)) = π polynomial
      rw [PiTensorProduct.lift.tprod]
      change (∏ k, π ((Pi.mulSingle j polynomial : Fin (n + 1) → MvPolynomial ι A) k)) = π polynomial
      rw [Finset.prod_eq_single j]
      · simp
      · intro k _ hkj
        simp [Pi.mulSingle, hkj]
      · simp
    exact hdiagonal.trans hpolynomial_kernel
  exact En.ideal_map (Ideal.mem_map_of_mem En.toD hslot)

end DividedPowerEnvelope.TensorPower
