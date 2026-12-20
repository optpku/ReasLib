/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.TensorProduct.Quotient
public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra

/-!
# Localization functor of ring deformation categories

A multiplicative subset `S ⊆ P` induces a functor
`deformationCategory Λ k P ⥤ deformationCategory Λ k (Localization S)`
sending a deformation `(A, Q) → (k, P)` to `(A, S_Q⁻¹ Q) → (k, S⁻¹ P)`,
where `S_Q` is the inverse image of `S` in `Q`.
-/

@[expose] public section

open CategoryTheory Functor
open scoped BasedFunctor

universe u

namespace FlatAlgebraCat

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {P : Type u} [CommRing P] [Algebra k P]

section
variable {A B Q R : Type*} [CommRing A] [CommRing B] [CommRing Q] [CommRing R]
  [Algebra A B] [Algebra A Q] [Algebra A R] [Algebra B R] [Algebra Q R]
  [IsScalarTower A B R] [IsScalarTower A Q R] [Algebra.IsPushout A B Q R]

/-- A surjective leg of an algebra pushout has the extended kernel. -/
private theorem localization_pushout_ker (hf : Function.Surjective (algebraMap A B)) :
    RingHom.ker (algebraMap Q R) = (RingHom.ker (algebraMap A B)).map (algebraMap A Q) := by
  haveI : Algebra.IsPushout A Q B R := Algebra.IsPushout.symm inferInstance
  let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot Q (RingHom.ker (algebraMap A B))).trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : Q ≃ₐ[Q] Q)
      (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A B) hf)).trans
        (Algebra.IsPushout.equiv A Q B R))
  ext q
  change algebraMap Q R q = 0 ↔ _
  rw [← e.commutes q, ← map_zero e, e.injective.eq_iff]
  exact Ideal.Quotient.eq_zero_iff_mem

/-- Nilpotence of a surjective kernel persists under algebra base change. -/
private theorem localization_pushout_nilpotent (hf : Function.Surjective (algebraMap A B))
    (hn : IsNilpotent (RingHom.ker (algebraMap A B)))
    {q : Q} (hq : algebraMap Q R q = 0) : IsNilpotent q := by
  have hq' : q ∈ (RingHom.ker (algebraMap A B)).map (algebraMap A Q) := by
    rw [← localization_pushout_ker (R := R) hf]
    exact hq
  obtain ⟨n, hn⟩ := hn
  refine ⟨n, ?_⟩
  simpa only [← Ideal.map_pow, hn, Ideal.zero_eq_bot, Ideal.map_bot, Ideal.mem_bot]
    using Ideal.pow_mem_pow hq' n
end

section

variable (Λ k)

end

end FlatAlgebraCat
