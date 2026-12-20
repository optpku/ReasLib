/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/Localization/Ideal.lean
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Localization.Ideal
public import ReasLib.LinearAlgebra.QuotientByIdeal.Mapped
public import ReasLib.RingTheory.Ideal.Avoidance
public import ReasLib.RingTheory.Jacobson.Ideal
import ReasLib.Tactic.StacksAttribute

/-! # Localization and quotients of rings -/

add_to_stacks 00CT "(1)" Ideal.localized'_eq_map
add_to_stacks 02C9 IsLocalization.map_under
add_to_stacks 00E3 IsLocalization.primeSpectrumOrderIso

@[expose] public section

section

variable {A : Type*} [CommRing A] (S : Submonoid A) (I : Ideal A)
variable (A_S : Type*) [CommRing A_S] [Algebra A A_S] [IsLocalization S A_S]

namespace IsLocalization

variable (Q : Type*) [CommRing Q] [Algebra (A ⧸ I) Q]
variable [IsLocalization (Algebra.algebraMapSubmonoid (A ⧸ I) S) Q]

/-- Localization commutes with quotients: for any localization
`Q` of `A/I` at the image `S̄` of `S`, there is a canonical algebra (in particular ring)
isomorphism `S̄⁻¹(A/I) ≅ S⁻¹A/S⁻¹I`. -/
@[stacks 00CT "(2)"]
noncomputable def quotientEquiv : Q ≃ₐ[A ⧸ I] A_S ⧸ I.map (algebraMap A A_S) :=
  algEquiv (Algebra.algebraMapSubmonoid (A ⧸ I) S) Q (A_S ⧸ I.map (algebraMap A A_S))

end IsLocalization

add_to_stacks 087P "base-ring quotient and localization" IsLocalization.quotientEquiv

/-- If a submonoid `S` absorbs an ideal `I` under addition, then `I` lands in the Jacobson
radical after localizing at `S`.

The hypothesis is exactly what makes every `1 + i/t` a unit downstairs: an element of
`I.map (algebraMap A A_S)` is `i/t` with `i ∈ I` and `t ∈ S`, so `(1 + i/t) * t = t + i`, which
`h` places back in `S` and which therefore becomes a unit. Note the proof never needs `i/t`
itself to be well-behaved — it only multiplies up by `t` and reads off
`isUnit_of_mul_isUnit_left`.

The motivating instance is `S.addIdeal I`, which absorbs `I` by construction; see
`Ideal.map_addIdeal_le_ringJacobson`. -/
theorem Ideal.map_le_ringJacobson_of_add_mem (h : ∀ s ∈ S, ∀ i ∈ I, s + i ∈ S) :
    I.map (algebraMap A A_S) ≤ Ring.jacobson A_S := by
  rw [Ideal.le_ringJacobson_iff_isUnit_one_add]
  rintro z hz
  obtain ⟨⟨i, t⟩, hit⟩ := (IsLocalization.mem_map_algebraMap_iff S A_S).1 hz
  refine isUnit_of_mul_isUnit_left (y := algebraMap A A_S t) ?_
  rw [add_mul, one_mul, hit, ← map_add]
  exact IsLocalization.map_units A_S ⟨(t : A) + (i : A), h t t.2 i i.2⟩

/-- Localizing the submodule `I • ⊤` gives the extended ideal acting on the localized module.

Three Mathlib rewrites in one place — `Submodule.localized'_smul`, `Ideal.localized'_eq_map`,
`Submodule.localized'_top` — which is the idiom Mathlib itself uses at
`RingTheory/Support.lean`'s `Module.support_quotient`. -/
theorem Submodule.localized'_smul_top {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module A X] [Module A Y] [Module A_S Y] [IsScalarTower A A_S Y]
    (φ : X →ₗ[A] Y) [IsLocalizedModule S φ] :
    (I • (⊤ : Submodule A X)).localized' A_S S φ = I.map (algebraMap A A_S) • ⊤ := by
  rw [Submodule.localized'_smul, Ideal.localized'_eq_map, Submodule.localized'_top]

section AddIdeal

variable {B : Type*} [CommRing B] (T : Submonoid B) (J : Ideal B)
variable (B_T : Type*) [CommRing B_T] [Algebra B B_T] [hT : IsLocalization (T.addIdeal J) B_T]

-- `hT` is what pins down `T`; the conclusion alone does not mention it.
include hT in
/-- Localizing at `T + J` sends `J` into the Jacobson radical.

This is the reason `T + J` is the submonoid Stacks 0GLX localizes at: it is the smallest
enlargement of `T` for which Nakayama's lemma applies to `J` downstairs. -/
theorem Ideal.map_addIdeal_le_ringJacobson :
    J.map (algebraMap B B_T) ≤ Ring.jacobson B_T :=
  Ideal.map_le_ringJacobson_of_add_mem (T.addIdeal J) J B_T
    fun _ ht _ hi => Submonoid.add_mem_addIdeal ht hi

end AddIdeal

end

universe u v

namespace IsLocalization

variable {R : Type u} [CommRing R]
variable {S : Type v} [CommRing S] [Algebra R S]
variable (M : Submonoid R) [IsLocalization M S]

/-- Tag `0AUG`: if `S` is the localization of `R` at `M`, then quotienting `S` by `K` is the
localization of `R ⧸ K.under R` at the image of `M`. This is the contraction-normalized form
of mathlib's quotient-localization instance. -/
@[stacks 0AUG "contraction-normalized quotient localization"]
noncomputable def quotientAlgEquivOfUnder (K : Ideal S) :
    Localization (Algebra.algebraMapSubmonoid (R ⧸ K.under R) M) ≃ₐ[R ⧸ K.under R]
      S ⧸ K := by
  let J : Ideal R := K.under R
  let Kmap : Ideal S := Ideal.map (algebraMap R S) J
  letI : Algebra (R ⧸ J) (S ⧸ Kmap) :=
    Ideal.Quotient.algebraQuotientMapQuotient
  have hKmap : Kmap = K := IsLocalization.map_under M S K
  letI : Kmap.LiesOver J := ⟨by
    simp [Ideal.under_def, J, hKmap]⟩
  letI : K.LiesOver J := ⟨by
    simp [Ideal.under_def, J]⟩
  let eLoc := IsLocalization.quotientEquiv M J S
    (Localization (Algebra.algebraMapSubmonoid (R ⧸ J) M))
  exact eLoc.trans (Ideal.Quotient.algEquivOfEqMap
    (p := J) (P := Kmap) (Q := K) (σ := (AlgEquiv.refl : S ≃ₐ[R] S)) (by
      change K = Ideal.map (RingHom.id S) Kmap
      rw [Ideal.map_id, hKmap]))

end IsLocalization

namespace Ideal

variable {R : Type u} [CommSemiring R]

/-- The canonical `R`-linear comparison between the localization of an ideal and its ideal map
to the localized ring.  This works for an arbitrary submonoid. -/
@[stacks 0523 "localized ideal comparison"]
noncomputable def localizationMapEquiv (T : Submonoid R) (I : Ideal R) :
    LocalizedModule T I ≃ₗ[R]
      Ideal.map (algebraMap R (Localization T)) I :=
  IsLocalizedModule.linearEquiv T
    (LocalizedModule.mkLinearMap T I)
    (Algebra.idealMap I (S := Localization T))

end Ideal

namespace IsLocalization

variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Algebra R A]
variable (M : Submonoid A) (I : Ideal R)
variable (T : Type*) [CommRing T] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
  [IsLocalization M T]

/-- For an ideal of the base ring, localizing the quotient of an algebra by the
extended ideal gives the quotient of the localization by the same base ideal.
The ring `Q` can be any model of the localization of the quotient. -/
@[stacks 087P]
noncomputable def quotientEquivOfTower (Q : Type*) [CommRing Q]
    [Algebra (A ⧸ I.map (algebraMap R A)) Q]
    [IsLocalization (Algebra.algebraMapSubmonoid (A ⧸ I.map (algebraMap R A)) M) Q] :
    Q ≃+* T ⧸ I.map (algebraMap R T) :=
  (quotientEquiv M (I.map (algebraMap R A)) T Q).toRingEquiv.trans <|
    Ideal.quotEquivOfEq (by rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq])

end IsLocalization
