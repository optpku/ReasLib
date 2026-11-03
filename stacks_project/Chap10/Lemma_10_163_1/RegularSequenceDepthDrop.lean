/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap10.Lemma_10_163_1.ClosedFiberDepthZero
public import ReasLib.LinearAlgebra.LinearMap.Ladder
public import ReasLib.LinearAlgebra.QuotientByIdeal.Mapped
public import ReasLib.RingTheory.Depth.RegularSequence
public import ReasLib.RingTheory.Depth.SupportDim
public import ReasLib.RingTheory.RingHom.Fiber.Quotient
public import ReasLib.RingTheory.Sequence.Regularity

@[expose] public section

open RingTheory Sequence Ideal IsLocalRing
open Ideal.Quotient.Map
open TensorProduct.AlgebraTensorModule
open scoped TensorProduct Pointwise Ideal.Fiber.Quotient Algebra.TensorProduct.Right

universe u v w x uA uP

section

variable {R : Type u} {S : Type v} {M : Type w} {N : Type x}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]
variable [IsNoetherianRing R] [IsNoetherianRing S]
variable [AddCommGroup M] [Module R M] [Module.Finite R M]
variable [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
variable [Module.Finite S N] [Module.Flat R N]

local notation "𝔪S" => Ideal.map (algebraMap R S) (maximalIdeal R)
local notation "ClosedFiber" => Ideal.Fiber (maximalIdeal R) S
local notation "ClosedFiberModule" => ClosedFiber ⊗[S] N

omit [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]
  [IsNoetherianRing R] [IsNoetherianRing S] [Module.Finite R M] [Module.Finite S N] in
/-- Helper for Lemma 10.163.1: a source nonzerodivisor stays regular after tensoring with the flat
target module `N`, viewed as an `S`-linear endomorphism of `N ⊗[R] M`. -/
lemma source_regular_on_tensor {x : R} (hreg : IsSMulRegular M x) :
    IsSMulRegular (N ⊗[R] M) (algebraMap R S x) := by
  have hTensor : IsSMulRegular (N ⊗[R] M) x :=
    IsSMulRegular.lTensor (R := R) (M := N) hreg
  -- Proof comment: the `S`-action by `algebraMap R S x` agrees with the restricted `R`-action by
  -- `x`, so the flat-tensor regularity statement applies verbatim.
  refine IsSMulRegular.of_right_eq_zero_of_smul ?_
  intro z hz
  exact hTensor.right_eq_zero_of_smul <| by
    simpa [Algebra.smul_def, mul_comm, mul_left_comm, mul_assoc] using hz

/-- Helper for Lemma 10.163.1: quotienting `N ⊗[R] M` by the source element `x` acting through
`R → S` agrees with tensoring `N` against the quotient `M / xM`. -/
noncomputable def tensor_quotient_by_source_element (x : R) :
    QuotSMulTop (algebraMap R S x) (N ⊗[R] M) ≃ₗ[S] N ⊗[R] QuotSMulTop x M := by
  let e₀ :
      ((S ⊗[R] M) ⊗[S] N) ≃ₗ[S] (N ⊗[R] M) :=
    (TensorProduct.comm S (S ⊗[R] M) N).trans <|
      TensorProduct.AlgebraTensorModule.cancelBaseChange R S S N M
  let e₁ :
      QuotSMulTop (algebraMap R S x) (N ⊗[R] M) ≃ₗ[S]
        QuotSMulTop (algebraMap R S x) ((S ⊗[R] M) ⊗[S] N) :=
    QuotSMulTop.congr (algebraMap R S x) e₀.symm
  let e₂ :
      QuotSMulTop (algebraMap R S x) ((S ⊗[R] M) ⊗[S] N) ≃ₗ[S]
        QuotSMulTop (algebraMap R S x) (S ⊗[R] M) ⊗[S] N :=
    (QuotSMulTop.quotSMulTopTensorEquivQuotSMulTop
      (r := algebraMap R S x) (M' := S ⊗[R] M) (M := N)).symm
  let e₃ :
      QuotSMulTop (algebraMap R S x) (S ⊗[R] M) ⊗[S] N ≃ₗ[S]
        (S ⊗[R] QuotSMulTop x M) ⊗[S] N :=
    (QuotSMulTop.algebraMapTensorEquivTensorQuotSMulTop
      (R := R) (r := x) (M := M) S).rTensor N
  let e₄ :
      (S ⊗[R] QuotSMulTop x M) ⊗[S] N ≃ₗ[S] N ⊗[R] QuotSMulTop x M :=
    (TensorProduct.comm S (S ⊗[R] QuotSMulTop x M) N).trans <|
      TensorProduct.AlgebraTensorModule.cancelBaseChange R S S N (QuotSMulTop x M)
  -- Proof comment: rewrite the tensor product through `S ⊗[R] M`, commute quotienting past the
  -- outer `S`-tensor factor, then use the standard base-change cancellation again on `M / xM`.
  exact e₁.trans (e₂.trans (e₃.trans e₄))

omit [IsLocalRing S] [IsLocalHom (algebraMap R S)]
  [IsNoetherianRing R] [IsNoetherianRing S]
  [Module R N] [IsScalarTower R S N] [Module.Finite S N] [Module.Flat R N] in
/-- Helper for Lemma 10.163.1: regularity of the lifted element on the canonical closed-fiber
module makes multiplication by its quotient class injective on the quotient model
`N ⧸ (𝔪S • ⊤)`. -/
lemma quotient_smul_injective_of_closed_fiber_regular {f : S}
    (hreg : IsSMulRegular ClosedFiberModule (algebraMap S ClosedFiber f)) :
    Function.Injective
      (LinearMap.lsmul (S ⧸ 𝔪S) (N ⧸ (𝔪S • (⊤ : Submodule S N))) (Ideal.Quotient.mk 𝔪S f)) := by
  let e := Ideal.Fiber.Quotient.maximalTensorModuleEquiv (R := R) (S := S)
    (maximalIdeal R) N
  intro x y hxy
  -- Proof comment: conjugate quotient multiplication through the closed-fiber owner equivalence,
  -- use regularity on `ClosedFiberModule`, and then pull equality back through the equivalence.
  apply e.symm.injective
  apply hreg
  apply e.injective
  calc
    e ((algebraMap S ClosedFiber f) • e.symm x) =
        (Ideal.Quotient.mk 𝔪S f) • e (e.symm x) := by
          simpa [e] using
            Ideal.Fiber.Quotient.maximalTensorModuleEquiv_smul_algebraMap
              (R := R) (S := S) (maximalIdeal R) N f (e.symm x)
    _ = (LinearMap.lsmul (S ⧸ 𝔪S)
          (N ⧸ (𝔪S • (⊤ : Submodule S N))) (Ideal.Quotient.mk 𝔪S f)) x := by
          simp
    _ = (LinearMap.lsmul (S ⧸ 𝔪S)
          (N ⧸ (𝔪S • (⊤ : Submodule S N))) (Ideal.Quotient.mk 𝔪S f)) y := hxy
    _ = (Ideal.Quotient.mk 𝔪S f) • e (e.symm y) := by
          simp
    _ = e ((algebraMap S ClosedFiber f) • e.symm y) := by
          symm
          simpa [e] using
            Ideal.Fiber.Quotient.maximalTensorModuleEquiv_smul_algebraMap
              (R := R) (S := S) (maximalIdeal R) N f (e.symm y)

omit [IsLocalRing S] [IsLocalHom (algebraMap R S)]
  [IsNoetherianRing R] [IsNoetherianRing S]
  [Module.Finite S N] [Module.Flat R N] in
/-- Helper for Lemma 10.163.1: closed-fiber regularity gives the exact injectivity hypothesis on
`N / maximalIdeal R • N` needed by Lemma `10.99.1` for multiplication by a lift `f : S`. -/
lemma quotient_multiplication_injective_of_closed_fiber_regular {f : S}
    (hreg : IsSMulRegular ClosedFiberModule (algebraMap S ClosedFiber f)) :
    Function.Injective
      (((LinearMap.lsmul S N f).restrictScalars R).quotientMapByIdeal (maximalIdeal R)) := by
  let e := smulTopQuotientEquiv (R := R) (S := S) (M := N) (maximalIdeal R)
  let v :
      (N ⧸ (𝔪S • (⊤ : Submodule S N))) →ₗ[R]
        N ⧸ (𝔪S • (⊤ : Submodule S N)) :=
    (LinearMap.lsmul (S ⧸ 𝔪S)
      (N ⧸ (𝔪S • (⊤ : Submodule S N))) (Ideal.Quotient.mk 𝔪S f)).restrictScalars R
  have hcompare :
      (((LinearMap.lsmul S N f).restrictScalars R).quotientMapByIdeal (maximalIdeal R)).comp
          e.toLinearMap =
        e.toLinearMap.comp v := by
    -- Proof comment: compare the two quotient maps on representatives and use the dedicated
    -- naturality lemma instead of unfolding the entire quotient-owner square globally.
    apply LinearMap.ext
    intro q
    obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective (𝔪S • (⊤ : Submodule S N)) q
    simpa [e, v, LinearMap.comp_apply] using
      smulTopQuotientEquiv_lsmul_mk (R := R) (S := S) (M := N)
        (maximalIdeal R) f n
  exact
    LinearMap.injective_of_ladder_linearEquiv (R := R) hcompare
      (quotient_smul_injective_of_closed_fiber_regular
        (R := R) (S := S) (N := N) hreg)

omit [IsNoetherianRing R] in
/-- Helper for Lemma 10.163.1: a lift of a closed-fiber regular element is regular on `N`, and
the quotient `N / fN` remains flat over `R`. -/
lemma lift_closed_fiber_regular_element {f : S}
    (hreg : IsSMulRegular ClosedFiberModule (algebraMap S ClosedFiber f)) :
    IsSMulRegular N f ∧ Module.Flat R (QuotSMulTop f N) := by
  let u : N →ₗ[S] N := LinearMap.lsmul S N f
  have hmod :
      Function.Injective
        (((LinearMap.lsmul S N f).restrictScalars R).quotientMapByIdeal (maximalIdeal R)) :=
    quotient_multiplication_injective_of_closed_fiber_regular
      (R := R) (S := S) (N := N) hreg
  have hu :
      Function.Injective (u.restrictScalars R) :=
    LinearMap.injective_of_mod_maximalIdeal_injective
      (R := R) (S := S) (M := N) (N := N) (u.restrictScalars R) hmod
  have hflat_range :
      Module.Flat R (N ⧸ LinearMap.range (u.restrictScalars R)) :=
    LinearMap.flat_quotient_range_of_mod_maximalIdeal_injective
      (R := R) (S := S) (M := N) (N := N) (u.restrictScalars R) hmod
  have hrange :
      LinearMap.range u = f • (⊤ : Submodule S N) := by
    ext n
    constructor
    · rintro ⟨m, rfl⟩
      exact Submodule.smul_mem_pointwise_smul m f (⊤ : Submodule S N) trivial
    · intro hn
      rcases (Submodule.mem_smul_pointwise_iff_exists n f (⊤ : Submodule S N)).1 hn with
        ⟨m, -, hm⟩
      exact ⟨m, by simpa [u] using hm⟩
  refine ⟨?_, ?_⟩
  · -- Proof comment: injectivity of the multiplication map is exactly scalar-regularity of `f`.
    refine IsSMulRegular.of_right_eq_zero_of_smul ?_
    intro n hn
    exact hu <| by simpa [u] using hn
  · -- Proof comment: the quotient by the range of multiplication by `f` is definitionally the
    -- quotient `QuotSMulTop f N`.
    have hflat_smul :
        Module.Flat R (N ⧸ (f • (⊤ : Submodule S N)).restrictScalars R) := by
      have hflat_range' := hflat_range
      rw [LinearMap.range_restrictScalars, hrange] at hflat_range'
      exact hflat_range'
    let eRestrict :
        (N ⧸ (f • (⊤ : Submodule S N)).restrictScalars R) ≃ₗ[R]
          N ⧸ (f • (⊤ : Submodule S N)) :=
      Submodule.Quotient.restrictScalarsEquiv R
        (f • (⊤ : Submodule S N))
    letI : Module.Flat R
        (N ⧸ (f • (⊤ : Submodule S N)).restrictScalars R) := hflat_smul
    have hflat_target : Module.Flat R
        (N ⧸ (f • (⊤ : Submodule S N))) :=
      Module.Flat.of_linearEquiv eRestrict.symm
    simpa [QuotSMulTop] using hflat_target

/-- Helper for Lemma 10.163.1: the maximal ideal of a Noetherian local ring cannot generate a
nonzero finite module, even in split universes. -/
private lemma maximalIdeal_smul_top_ne_top_for_entry
    {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {P : Type*} [AddCommGroup P] [Module A P] [Module.Finite A P] [Nontrivial P] :
    maximalIdeal A • (⊤ : Submodule A P) ≠ ⊤ := by
  -- Proof comment: this is Nakayama's lemma in the Jacobson-ideal form for the maximal ideal.
  simpa [ne_comm] using
    (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      (IsLocalRing.maximalIdeal_le_jacobson (Module.annihilator A P)))

end
