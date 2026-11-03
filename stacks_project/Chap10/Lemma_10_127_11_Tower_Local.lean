/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap10.Lemma_10_127_11_Pre

@[expose] public section

/-!
# Localized tower API for Lemma 10.127.11

@stack 00QV
-/

open scoped TensorProduct Algebra.TensorProduct.Right

universe u

section SameUniverse

/-- Tensor-product ring-hom extensionality with both generators named explicitly. -/
theorem towerLocal_tensorRingHom_eq_of_generators
    {R A B C D : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [CommRing D] [Algebra R A] [Algebra R B] [Algebra R C]
    (γ : C ⊗[R] B →+* D) (α : A ⊗[R] B →+* C ⊗[R] B)
    (δ : A ⊗[R] B →+* D)
    (hleft : ∀ x : A, γ (α (x ⊗ₜ[R] (1 : B))) = δ (x ⊗ₜ[R] (1 : B)))
    (hright : ∀ y : B, γ (α ((1 : A) ⊗ₜ[R] y)) = δ ((1 : A) ⊗ₜ[R] y)) :
    γ.comp α = δ := by
  apply Algebra.TensorProduct.ringHom_ext
  · apply RingHom.ext
    intro x
    simpa [RingHom.comp_apply] using hleft x
  · apply RingHom.ext
    intro y
    simpa [RingHom.comp_apply, Algebra.TensorProduct.includeRight_apply] using hright y

/-- The raw source of one descended transition, with the stage algebra fixed to the directed-system
map.  Keeping this instance fixed avoids later unification against arbitrary local algebra
instances. -/
abbrev towerLocalT0
    {R : Type u} [CommRing R]
    (A₀ : DirectedLocalHomApproximation.{u, u, u} (RingHom.id R))
    (i₀ : A₀.Λ) (P₀ : Type u) [CommRing P₀] [Algebra (A₀.RStage i₀) P₀]
    (j k : Set.Ici i₀) (hjk : j ≤ k) : Type u :=
  letI : Algebra (A₀.RStage j.1) (A₀.RStage k.1) := (A₀.map j.1 k.1 hjk).toAlgebra
  descendedTailRawStage A₀ i₀ P₀ j ⊗[A₀.RStage j.1] A₀.RStage k.1

/-- Forward compatibility for the named tensor bridge. -/
theorem towerLocal_tensorBridge_forward_comp
    {R Sj Rk U : Type u} [CommRing R] [CommRing Sj] [CommRing Rk] [CommRing U]
    [Algebra R Rk]
    (alg1 alg2 : Algebra R Sj) (halg : alg1 = alg2)
    (g : (letI := alg1; Sj ⊗[R] Rk) →+* U)
    (z : letI := alg1; Sj ⊗[R] Rk) :
    g z =
      (g.comp (tensorRingHomOfAlgEqSymm (R := R) (Sj := Sj) (Rk := Rk) alg1 alg2 halg))
        (tensorRingEquivOfAlgEq (R := R) (Sj := Sj) (Rk := Rk) alg1 alg2 halg z) := by
  dsimp [tensorRingHomOfAlgEqSymm, RingHom.comp_apply]
  rw [RingEquiv.symm_apply_apply]

end SameUniverse
