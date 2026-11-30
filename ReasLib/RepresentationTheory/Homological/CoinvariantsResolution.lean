/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
public import Mathlib.RepresentationTheory.Rep.Iso
public import ReasLib.RepresentationTheory.Coinvariants.Complex
public import ReasLib.RepresentationTheory.Coinvariants.Functor
public import ReasLib.RepresentationTheory.MonoidAlgebra.Trivial

/-!
# Coinvariants of restricted projective resolutions
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex MonoidalCategory
open scoped MonoidAlgebra

noncomputable section

universe u

namespace MonoidAlgebra

section RingCoefficients

variable {Λ G Γ : Type u} [Ring Λ] [Group G] [Monoid Γ]
variable (S : NatMonoidExtension G Γ)

/-- Restriction of a monoid-algebra complex along the kernel-group inclusion. -/
@[expose, reducible] def restrictModuleComplex
    (P : ChainComplex (ModuleCat.{u} (Λ[Γ])) ℕ) :
    ChainComplex (ModuleCat.{u} (Λ[G])) ℕ :=
  ((ModuleCat.restrictScalars (mapDomainRingHom Λ S.inl)).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj P

private def restrictModuleTrivialIso :
    (ModuleCat.restrictScalars (mapDomainRingHom Λ S.inl)).obj (trivialModule Λ Γ) ≅
      trivialModule Λ G :=
  (ModuleCat.restrictScalarsComp'App (mapDomainRingHom Λ S.inl)
    (augmentation Λ Γ) (augmentation Λ G) (by
      apply MonoidAlgebra.ringHom_ext <;> intro x <;>
        simp [mapDomainRingHom_apply]) (ModuleCat.of Λ Λ)).symm

variable (P : ChainComplex (ModuleCat.{u} (Λ[Γ])) ℕ)

/-- The restricted augmentation onto the trivial kernel-group module. -/
def restrictModuleπ
    (ε : P ⟶ (ChainComplex.single₀ (ModuleCat.{u} (Λ[Γ]))).obj (trivialModule Λ Γ)) :
    restrictModuleComplex S P ⟶
      (ChainComplex.single₀ (ModuleCat.{u} (Λ[G]))).obj (trivialModule Λ G) :=
  let aug := ChainComplex.toSingle₀Equiv P (trivialModule Λ Γ) ε
  (ChainComplex.toSingle₀Equiv (restrictModuleComplex S P) (trivialModule Λ G)).symm
    ⟨(ModuleCat.restrictScalars (mapDomainRingHom Λ S.inl)).map aug.val ≫
        (restrictModuleTrivialIso S).hom, by
      change (ModuleCat.restrictScalars (mapDomainRingHom Λ S.inl)).map (P.d 1 0) ≫
        ((ModuleCat.restrictScalars (mapDomainRingHom Λ S.inl)).map aug.val ≫
          (restrictModuleTrivialIso S).hom) = 0
      rw [← Category.assoc, ← Functor.map_comp, aug.property, Functor.map_zero, zero_comp]⟩

variable [∀ n, Module (Λ[G]) (P.X n)] [∀ n, Module Λ (P.X n)]
variable [∀ n, IsScalarTower Λ (Λ[Γ]) (P.X n)]
variable [∀ n, IsScalarTower Λ (Λ[G]) (P.X n)]
variable [hRestriction : ∀ n, IsRestrictionAlongInl Λ S (P.X n)]

private def restrictModuleCarrierLinearEquiv (M : ModuleCat.{u} (Λ[Γ]))
    [Module Λ M] [IsScalarTower Λ (Λ[Γ]) M] :
    (ModuleCat.restrictScalars (singleOneRingHom : Λ →+* Λ[G])).obj
      ((ModuleCat.restrictScalars (mapDomainRingHom Λ S.inl)).obj M) ≃ₗ[Λ] M :=
  { AddEquiv.refl _ with
    map_smul' := fun a x ↦ by
      change mapDomainRingHom Λ S.inl (single 1 a) • (show M from x) =
        a • (show M from x)
      simpa [mapDomainRingHom_apply, one_def, smul_single] using
        (smul_one_smul (Λ[Γ]) a (show M from x)) }

variable [Finite G] [hFinite : ∀ n, Module.Finite (Λ[G]) (P.X n)]
variable [hProjective : ∀ n, Module.Projective (Λ[G]) (P.X n)]

end RingCoefficients

variable {Λ G Γ : Type u} [CommRing Λ] [Group G] [Monoid Γ]
variable (S : NatMonoidExtension G Γ)

/-- Restriction along the kernel inclusion, followed by conversion to a representation. -/
@[expose, reducible] def restrictToRep : ModuleCat.{u} (Λ[Γ]) ⥤ Rep.{u} Λ G :=
  ModuleCat.restrictScalars (mapDomainRingHom Λ S.inl) ⋙ Rep.ofModuleMonoidAlgebra

/-- A monoid-algebra complex restricted to a complex of kernel-group representations. -/
@[expose, reducible] def restrictComplex (P : ChainComplex (ModuleCat.{u} (Λ[Γ])) ℕ) :
    ChainComplex (Rep.{u} Λ G) ℕ :=
  ((restrictToRep S).mapHomologicalComplex (ComplexShape.down ℕ)).obj P

/-- The restricted complex has the termwise restricted representations as its terms. -/
theorem restrictComplex_X (P : ChainComplex (ModuleCat.{u} (Λ[Γ])) ℕ) (n : ℕ) :
    (restrictComplex S P).X n = (restrictToRep S).obj (P.X n) := rfl

/-- The carrier identification of a restricted representation is coefficient-linear when
the original coefficient action is compatible with its monoid-algebra action. -/
def restrictCarrierLinearEquiv (M : ModuleCat.{u} (Λ[Γ])) [Module Λ M]
    [IsScalarTower Λ (Λ[Γ]) M] : ((restrictToRep S).obj M).V ≃ₗ[Λ] M :=
  { AddEquiv.refl _ with
    map_smul' := fun a x ↦ by
      change mapDomainRingHom Λ S.inl (algebraMap Λ (Λ[G]) a) • (show M from x) =
        a • (show M from x)
      rw [mapDomainRingHom_apply, mapDomain_algebraMap]
      exact algebraMap_smul (Λ[Γ]) a (show M from x) }

private theorem restrictCarrier_ρ (M : ModuleCat.{u} (Λ[Γ]))
    [Module (Λ[G]) M] [Module Λ M] [IsScalarTower Λ (Λ[Γ]) M]
    [IsRestrictionAlongInl Λ S M] (g : G) (x : ((restrictToRep S).obj M).V) :
    restrictCarrierLinearEquiv S M (((restrictToRep S).obj M).ρ g x) =
      (single g (1 : Λ) : Λ[G]) • restrictCarrierLinearEquiv S M x := by
  change mapDomainRingHom Λ S.inl (single g 1) • (show M from x) =
    (single g (1 : Λ) : Λ[G]) • (show M from x)
  exact (IsRestrictionAlongInl.smul_eq _ _).symm

/-- Restricting the trivial monoid-algebra module gives the trivial kernel-group representation. -/
def restrictTrivialIso :
    (restrictToRep S).obj (trivialModule Λ Γ) ≅ Rep.trivial Λ G Λ :=
  Rep.mkIso (ρ := ((restrictToRep S).obj (trivialModule Λ Γ)).ρ)
    (σ := (Rep.trivial Λ G Λ).ρ) (Representation.Equiv.mk
    (ρ := ((restrictToRep S).obj (trivialModule Λ Γ)).ρ)
    (σ := (Rep.trivial Λ G Λ).ρ)
    (show ((restrictToRep S).obj (trivialModule Λ Γ)).V ≃ₗ[Λ] Λ from
    { AddEquiv.refl _ with
      map_smul' := fun a x ↦ by
        change augmentation Λ Γ (mapDomainRingHom Λ S.inl (algebraMap Λ (Λ[G]) a)) •
          (show Λ from x) = a • (show Λ from x)
        simp [mapDomainRingHom_apply, coe_algebraMap] })
    fun g ↦ by
      ext x
      change augmentation Λ Γ (mapDomainRingHom Λ S.inl (single g 1)) •
        (show Λ from x) = (show Λ from x)
      simp only [mapDomainRingHom_apply, mapDomain_single, augmentation_single]
      exact one_smul Λ (show Λ from x))

variable (P : ChainComplex (ModuleCat.{u} (Λ[Γ])) ℕ)
variable [∀ n, Module (Λ[G]) (P.X n)] [∀ n, Module Λ (P.X n)]
variable [∀ n, IsScalarTower Λ (Λ[Γ]) (P.X n)]
variable [∀ n, IsScalarTower Λ (Λ[G]) (P.X n)]
variable [hRestriction : ∀ n, IsRestrictionAlongInl Λ S (P.X n)]

/-- The augmentation of a complex restricted to kernel-group representations. -/
def restrictπ
    (ε : P ⟶ (ChainComplex.single₀ (ModuleCat.{u} (Λ[Γ]))).obj (trivialModule Λ Γ)) :
    restrictComplex S P ⟶
      (ChainComplex.single₀ (Rep.{u} Λ G)).obj (Rep.trivial Λ G Λ) :=
  let aug := ChainComplex.toSingle₀Equiv P (trivialModule Λ Γ) ε
  (ChainComplex.toSingle₀Equiv (restrictComplex S P) (Rep.trivial Λ G Λ)).symm
    ⟨(restrictToRep S).map aug.val ≫ (restrictTrivialIso S).hom, by
      change (restrictToRep S).map (P.d 1 0) ≫
        ((restrictToRep S).map aug.val ≫ (restrictTrivialIso S).hom) = 0
      rw [← Category.assoc, ← Functor.map_comp, aug.property, Functor.map_zero, zero_comp]⟩

variable [Finite G] [hFinite : ∀ n, Module.Finite (Λ[G]) (P.X n)]
variable [hProjective : ∀ n, Module.Projective (Λ[G]) (P.X n)]

end MonoidAlgebra
