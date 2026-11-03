/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.Envelope.Crystalline
public import stacks_project.Chap60.«60_17_0_4_TensorPower»

@[expose] public section

universe u

open DividedPowers DividedPowers.PAdic

/-- The iterated tensor-power presentation remains surjective onto `C`. -/
private theorem tensorPowerAlgHom_surjective
    {A C : Type u} [CommRing A] [CommRing C] [Algebra A C] {ι : Type u}
    (π : MvPolynomial ι A →ₐ[A] C) (hπ : Function.Surjective π) (n : ℕ) :
    Function.Surjective (tensorPowerAlgHom π n) := by
  intro value
  obtain ⟨polynomial, hpolynomial⟩ := hπ value
  cases n with
  | zero => exact ⟨polynomial, hpolynomial⟩
  | succ stage =>
      refine ⟨polynomial ⊗ₜ[A] 1, ?_⟩
      change Algebra.TensorProduct.productMap π (tensorPowerAlgHom π stage)
        (polynomial ⊗ₜ[A] 1) = value
      rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, hpolynomial]

