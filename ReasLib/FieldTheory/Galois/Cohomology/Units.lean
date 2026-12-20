/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RepresentationTheory.Homological.ContCohomology.DiscreteCochains
public import ReasLib.Algebra.GroupCohomology.ProjectiveLinearBoundary
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Separable-closure units as a discrete Galois module

For a separable closure of a field, the absolute Galois group acts on the multiplicative
group of units by field automorphisms. The definition `GaloisCohomology.unitsModule`
views these units additively as a module over the integers. Each unit has an open
stabilizer in the Krull topology, so the discrete coefficient module has a continuous
Galois action.
-/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Action CategoryTheory.Action.ModuleCat

namespace GaloisCohomology

variable (K : Type u) (Ksep : Type v) [Field K] [Field Ksep]
variable [Algebra K Ksep] [IsSepClosure K Ksep]

/-- The identity Galois automorphism induces the identity integral linear endomorphism of units. -/
theorem unitsAction_map_one :
    End.of (ModuleCat.ofHom
      ((MulDistribMulAction.toMonoidHom (A := Ksepˣ) (1 : Gal(Ksep / K))).toAdditive.toIntLinearMap)) =
        (1 : End (ModuleCat.of ℤ (Additive Ksepˣ))) := by
  apply End.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change Additive.ofMul ((1 : Gal(Ksep / K)) • (Additive.toMul x : Ksepˣ)) = x
  exact congrArg Additive.ofMul (one_smul (Gal(Ksep / K)) (Additive.toMul x : Ksepˣ))

/-- Composition of Galois automorphisms induces composition of integral linear maps on units. -/
theorem unitsAction_map_mul (σ τ : Gal(Ksep / K)) :
    ModuleCat.ofHom
      ((MulDistribMulAction.toMonoidHom (A := Ksepˣ) (σ * τ)).toAdditive.toIntLinearMap) =
      ModuleCat.ofHom
        ((MulDistribMulAction.toMonoidHom (A := Ksepˣ) τ).toAdditive.toIntLinearMap) ≫
      ModuleCat.ofHom
        ((MulDistribMulAction.toMonoidHom (A := Ksepˣ) σ).toAdditive.toIntLinearMap) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change Additive.ofMul ((σ * τ) • (Additive.toMul x : Ksepˣ)) =
    Additive.ofMul (σ • (τ • (Additive.toMul x : Ksepˣ)))
  exact congrArg Additive.ofMul (mul_smul σ τ (Additive.toMul x : Ksepˣ))

/-- The integral linear action of the absolute Galois group on separable-closure units. -/
noncomputable def unitsAction : Gal(Ksep / K) →* End (ModuleCat.of ℤ (Additive Ksepˣ)) where
  toFun σ := End.of (ModuleCat.ofHom
    ((MulDistribMulAction.toMonoidHom (A := Ksepˣ) σ).toAdditive.toIntLinearMap))
  map_one' := unitsAction_map_one K Ksep
  map_mul' σ τ := End.ext (unitsAction_map_mul K Ksep σ τ)

/-- Every separable-closure unit has open stabilizer for the canonical Galois action. -/
theorem unitsAction_openStabilizer :
    openStabilizer ℤ (Gal(Ksep / K))
      { V := ModuleCat.of ℤ (Additive Ksepˣ), ρ := unitsAction K Ksep } := by
  let X : _root_.Action (ModuleCat ℤ) (Gal(Ksep / K)) :=
    { V := ModuleCat.of ℤ (Additive Ksepˣ), ρ := unitsAction K Ksep }
  change openStabilizer ℤ (Gal(Ksep / K)) X
  intro x
  have h :
      (@MulAction.stabilizer (Gal(Ksep / K)) X.V _
        (actionMulAction ℤ (Gal(Ksep / K)) X) x : Set (Gal(Ksep / K))) =
      (MulAction.stabilizer (Gal(Ksep / K))
        ((Additive.toMul x : Ksepˣ) : Ksep) : Set (Gal(Ksep / K))) := by
    ext σ
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    change σ • (Additive.toMul x : Ksepˣ) = Additive.toMul x ↔
      σ • ((Additive.toMul x : Ksepˣ) : Ksep) = ((Additive.toMul x : Ksepˣ) : Ksep)
    exact Units.ext_iff
  rw [h]
  exact stabilizer_isOpen_of_isIntegral (K := K) ((Additive.toMul x : Ksepˣ) : Ksep)

/-- The discrete integral Galois module of separable-closure units, viewed additively. -/
noncomputable def unitsModule : DiscreteModuleCat ℤ (Gal(Ksep / K)) :=
  ⟨{ V := ModuleCat.of ℤ (Additive Ksepˣ), ρ := unitsAction K Ksep },
    unitsAction_openStabilizer K Ksep⟩

/-- The underlying integral module of the units representation is `Additive Ksepˣ`. -/
theorem unitsModule_obj :
    (unitsModule K Ksep).obj.V = ModuleCat.of ℤ (Additive Ksepˣ) := rfl

/-- The units representation acts by the additive form of the canonical Galois action. -/
theorem unitsModule_rho (σ : Gal(Ksep / K)) :
    (unitsModule K Ksep).obj.ρ σ = End.of (ModuleCat.ofHom
      ((MulDistribMulAction.toMonoidHom (A := Ksepˣ) σ).toAdditive.toIntLinearMap)) := rfl

/-- A boundary difference gives equal homology classes in a topological-module short complex. -/
private theorem homologyClass_eq_of_sub_eq_boundary
    {R : Type*} [Ring R] [TopologicalSpace R]
    (S : ShortComplex (TopModuleCat R)) (b c : TopModuleCat.ker S.g)
    (a : S.X₁) (h : S.f.hom a = b.1 - c.1) :
    let e : TopModuleCat.ker S.g ≅ S.cycles :=
      S.isoCyclesOfIsLimit (TopModuleCat.isLimitKer S.g)
    S.homologyπ.hom (e.hom.hom b) = S.homologyπ.hom (e.hom.hom c) := by
  let e : TopModuleCat.ker S.g ≅ S.cycles :=
    S.isoCyclesOfIsLimit (TopModuleCat.isLimitKer S.g)
  let D : S.X₁ ⟶ TopModuleCat.ker S.g := TopModuleCat.ofHom
    (S.f.hom.codRestrict S.g.hom.ker fun x ↦
      LinearMap.mem_ker.mpr (ConcreteCategory.congr_hom S.zero x))
  have hD : D ≫ e.hom = S.toCycles := by
    apply (cancel_mono S.iCycles).mp
    calc
      (D ≫ e.hom) ≫ S.iCycles = D ≫ (e.hom ≫ S.iCycles) := Category.assoc _ _ _
      _ = D ≫ TopModuleCat.kerι S.g := by
        rw [show e.hom ≫ S.iCycles = TopModuleCat.kerι S.g from
          S.isoCyclesOfIsLimit_hom_iCycles (TopModuleCat.isLimitKer S.g)]
      _ = S.f := rfl
      _ = S.toCycles ≫ S.iCycles := S.toCycles_i.symm
  have hboundary : D ≫ e.hom ≫ S.homologyπ = 0 := by
    rw [← Category.assoc, hD, S.toCycles_comp_homologyπ]
  have hdiff : D a = b - c := Subtype.ext h
  have hzero : S.homologyπ.hom (e.hom.hom (b - c)) = 0 := by
    rw [← hdiff]
    exact ConcreteCategory.congr_hom hboundary a
  rw [e.hom.hom.map_sub b c,
    S.homologyπ.hom.map_sub (e.hom.hom b) (e.hom.hom c)] at hzero
  exact sub_eq_zero.mp hzero

end GaloisCohomology

end
