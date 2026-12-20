/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.BaseChange
public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int

/-!
# Flat base change for the integer-indexed Berthelot-Ogus eta operator

The degreewise comparison is defined for every ring map as soon as the source and target
complexes carry the regularity needed by the divided-differential model.  Flatness is used only
to produce the target regularity and prove that the resulting canonical comparison is an
isomorphism.

@stack 0GSR
-/

@[expose] public section

open CategoryTheory
open HomologicalComplex
open scoped TensorProduct ChangeOfRings

noncomputable section

universe u v w

namespace CochainComplex.BerthelotOgus.Int

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

namespace BaseChange

/-- Scalar extension on integer-indexed cochain complexes. -/
@[stacks 0GSR "scalar extension of integer-indexed cochain complexes"]
noncomputable abbrev scalarExtension :=
  (ModuleCat.extendScalars.{u, v, max v w}
    (algebraMap A B)).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The ambient degree map from the scalar extension of an integer eta term to the scalar
extension of the corresponding term of the original complex. -/
@[stacks 0GSR "ambient integer eta base-change map"]
noncomputable def inclusionLinear
    (f : A) (K : CochainComplex (ModuleCat.{max v w} A) ℤ) (i : ℤ) :
    (ModuleCat.extendScalars (algebraMap A B)).obj
        (ModuleCat.of A (term f K i)) →ₗ[B]
      (ModuleCat.extendScalars (algebraMap A B)).obj (K.X i) :=
  ((ModuleCat.extendScalars (algebraMap A B)).map
    (ModuleCat.ofHom (term f K i).subtype)).hom

/-- The ambient scalar-extension map sends an extended integer eta term into the eta term of
the scalar-extended complex. -/
theorem inclusion_mem
    (f : A) (K : CochainComplex (ModuleCat.{max v w} A) ℤ) (i : ℤ)
    (x : (ModuleCat.extendScalars (algebraMap A B)).obj
      (ModuleCat.of A (term f K i))) :
    inclusionLinear (B := B) f K i x ∈
      term (algebraMap A B f) ((scalarExtension (A := A) (B := B)).obj K) i := by
  letI := (algebraMap A B).toAlgebra
  revert x
  change ∀ x : B ⊗[A] term f K i, ∃ y : B ⊗[A] K.X (i + 1),
    algebraMap A B f • y = (K.d i (i + 1)).hom.baseChange B
      ((term f K i).subtype.baseChange B x)
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul b x =>
      obtain ⟨y, hy⟩ := x.property
      change f • y = K.d i (i + 1) x at hy
      refine ⟨b ⊗ₜ[A] y, ?_⟩
      change algebraMap A B f • (b ⊗ₜ[A] y) = b ⊗ₜ[A] (K.d i (i + 1) x)
      rw [← hy, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      rfl
  | add x y hx hy =>
      obtain ⟨z, hz⟩ := hx
      obtain ⟨t, ht⟩ := hy
      exact ⟨z + t, by simp [smul_add, hz, ht]⟩

/-- The canonical degree map from the scalar extension of an integer eta term to the
corresponding eta term after scalar extension. -/
@[stacks 0GSR "degreewise integer eta base-change map"]
noncomputable def termLinear
    (f : A) (K : CochainComplex (ModuleCat.{max v w} A) ℤ) (i : ℤ) :
    (ModuleCat.extendScalars (algebraMap A B)).obj
        (ModuleCat.of A (term f K i)) →ₗ[B]
      term (algebraMap A B f) ((scalarExtension (A := A) (B := B)).obj K) i :=
  (inclusionLinear (B := B) f K i).codRestrict _ (inclusion_mem (B := B) f K i)

/-- The bundled canonical degree comparison for integer eta terms. -/
@[stacks 0GSR "bundled degreewise integer eta comparison"]
noncomputable def termHom
    (f : A) (K : CochainComplex (ModuleCat.{max v w} A) ℤ) (i : ℤ) :
    (ModuleCat.extendScalars (algebraMap A B)).obj
        (ModuleCat.of A (term f K i)) ⟶
      ModuleCat.of B
        (term (algebraMap A B f) ((scalarExtension (A := A) (B := B)).obj K) i) :=
  ConcreteCategory.ofHom (C := ModuleCat B) (termLinear (B := B) f K i)

/-- The underlying linear map of the bundled degree comparison is `termLinear`. -/
@[simp]
theorem termHom_hom
    (f : A) (K : CochainComplex (ModuleCat.{max v w} A) ℤ) (i : ℤ) :
    (termHom (B := B) f K i).hom = termLinear (B := B) f K i := rfl

end BaseChange

private theorem restrictScalars_flat [Module.Flat A B] :
    Module.Flat A ((ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B)) :=
  Module.Flat.of_linearEquiv
    (show ((ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B)) ≃ₗ[A] B from
      { __ := AddEquiv.refl B
        map_smul' := fun a b ↦ (Algebra.smul_def (R := A) (A := B) a b).symm })

/-- Flat scalar extension preserves termwise regularity for an integer-indexed cochain
complex. -/
@[stacks 0GSR "termwise regularity under flat base change"]
theorem IsTermwiseTorsionFree.scalarExtension [Module.Flat A B] {f : A}
    {K : CochainComplex (ModuleCat.{max v w} A) ℤ}
    (hK : IsTermwiseTorsionFree f K) :
    IsTermwiseTorsionFree (algebraMap A B f)
      ((BaseChange.scalarExtension (A := A) (B := B)).obj K) := by
  have hflat := restrictScalars_flat (A := A) (B := B)
  letI := (algebraMap A B).toAlgebra
  letI : Module.Flat A B := hflat
  intro i
  change Function.Injective (fun x : B ⊗[A] K.X i ↦ algebraMap A B f • x)
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := B)
    (LinearMap.lsmul A (K.X i) f) (hK i)
  have hsmul : ∀ x : B ⊗[A] K.X i,
      (LinearMap.lsmul A (K.X i) f).lTensor B x = algebraMap A B f • x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul b x =>
        change b ⊗ₜ[A, algebraMap A B] (f • x) =
          algebraMap A B f • (b ⊗ₜ[A, algebraMap A B] x)
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        rfl
    | add x y hx hy => simp [hx, hy, smul_add]
  intro x y h
  apply hinj
  simpa only [hsmul] using h

namespace BaseChange

/-- Flat scalar extension lifts the bundled integer regular domain to the corresponding domain
over the target ring. -/
@[stacks 0GSR "flat scalar extension of the bundled integer eta domain"]
noncomputable def domainScalarExtension [Module.Flat A B] (f : A) :
    Domain f ⥤ Domain (algebraMap A B f) :=
  ObjectProperty.lift _
    (ObjectProperty.ι
      (HomologicalComplex.IsTermwiseSMulRegular (r := f) :
        ObjectProperty (CochainComplex (ModuleCat.{max v w} A) ℤ)) ⋙
      scalarExtension (A := A) (B := B))
    (fun K ↦ IsTermwiseTorsionFree.scalarExtension (A := A) (B := B) K.property)

/-- Flat base change preserves the divisibility submodule in each degree. -/
theorem termLinear_bijective [Module.Flat A B]
    (f : A) (K : CochainComplex (ModuleCat.{max v w} A) ℤ) (i : ℤ) :
    Function.Bijective (termLinear (B := B) f K i) := by
  have hflat := restrictScalars_flat (A := A) (B := B)
  letI := (algebraMap A B).toAlgebra
  letI : Module.Flat A B := hflat
  constructor
  · intro x y h
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := B)
      (term f K i).subtype (term f K i).injective_subtype
    exact congrArg Subtype.val h
  · let p := LinearMap.range (LinearMap.lsmul A (K.X (i + 1)) f)
    let q := p.mkQ
    let g := q.comp (K.d i (i + 1)).hom
    have hex : Function.Exact (term f K i).subtype g := by
      rw [LinearMap.exact_iff, LinearMap.ker_comp, Submodule.ker_mkQ,
        Submodule.range_subtype]
      rfl
    have hexB := Module.Flat.lTensor_exact B hex
    let qB := q.baseChange B
    let dB := (K.d i (i + 1)).hom.baseChange B
    have hqsmul (z : K.X (i + 1)) : q (f • z) = 0 :=
      (Submodule.Quotient.mk_eq_zero p).mpr ⟨z, rfl⟩
    have hqB : ∀ y : B ⊗[A] K.X (i + 1), qB (algebraMap A B f • y) = 0 := by
      intro y
      rw [map_smul]
      induction y using TensorProduct.inductionOn with
      | tmul b z =>
          change algebraMap A B f • (b ⊗ₜ[A, algebraMap A B] (q z)) = 0
          rw [TensorProduct.smul_tmul']
          change (f • b) ⊗ₜ[A, algebraMap A B] (q z) = 0
          rw [TensorProduct.smul_tmul, ← q.map_smul, hqsmul, TensorProduct.tmul_zero]
      | add x y hx hy => simp [smul_add, hx, hy]
    have hgB : ∀ x, g.lTensor B x =
        qB (dB x) := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul b z => rfl
      | add x y hx hy => simp [hx, hy]
    rintro ⟨x, hx⟩
    change ∃ y : B ⊗[A] K.X (i + 1), algebraMap A B f • y = dB x at hx
    obtain ⟨y, hy⟩ := hx
    have hz : g.lTensor B x = 0 := by
      calc
        g.lTensor B x = qB (dB x) := hgB x
        _ = qB (algebraMap A B f • y) := congrArg (fun z ↦ qB z) hy.symm
        _ = 0 := hqB y
    obtain ⟨t, ht⟩ := (hexB x).mp hz
    exact ⟨t, Subtype.ext ht⟩

end BaseChange

end CochainComplex.BerthelotOgus.Int
