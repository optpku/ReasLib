/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.PolynomialSite.Differentials
public import ReasLib.Algebra.PolynomialTower
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Kaehler.JacobiZariski

/-!
# Differential transitivity on polynomial squares

The three projections of polynomial squares carry a canonical sequence of
scalar-extended differential modules, and hence a sequence of sheaves for the bottom topology.
-/

@[expose] public section

open CategoryTheory Opposite
open CommAlgCat.Over.Polynomial.Site
open scoped TensorProduct ChangeOfRings

noncomputable section

universe u

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false

namespace Algebra.PolynomialTower

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]

variable {A B C}

private instance algebraPQ (X : PolynomialTower A B C) : Algebra (P X) (Q X) :=
  (toQ X).hom.toRingHom.toAlgebra

private instance algebraPB (X : PolynomialTower A B C) : Algebra (P X) B :=
  algebraToBase (base X)

private instance algebraQC (X : PolynomialTower A B C) : Algebra (Q X) C :=
  algebraToBase (overA X)

private instance algebraPC (X : PolynomialTower A B C) : Algebra (P X) C :=
  ((toC X).hom.toRingHom.comp (toQ X).hom.toRingHom).toAlgebra

private instance towerAPQ (X : PolynomialTower A B C) : IsScalarTower A (P X) (Q X) :=
  IsScalarTower.of_algHom (toQ X).hom

private instance towerPQC (X : PolynomialTower A B C) : IsScalarTower (P X) (Q X) C :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private instance towerPBC (X : PolynomialTower A B C) : IsScalarTower (P X) B C :=
  IsScalarTower.of_algebraMap_eq fun p ↦ (toCOverP_commutes X p).symm

private instance towerAQC (X : PolynomialTower A B C) : IsScalarTower A (Q X) C :=
  IsScalarTower.of_algHom (toC X).hom

private instance algebraQTensor (X : PolynomialTower A B C) :
    Algebra (Q X) (tensorOverBase X).obj.left :=
  by
    change Algebra (Q X) ((Q X) ⊗[P X] B)
    exact Algebra.TensorProduct.leftAlgebra

private instance algebraPTensor (X : PolynomialTower A B C) :
    Algebra (P X) (tensorOverBase X).obj.left :=
  by
    change Algebra (P X) ((Q X) ⊗[P X] B)
    exact Algebra.TensorProduct.instAlgebra

private instance towerPQTensor (X : PolynomialTower A B C) :
    IsScalarTower (P X) (Q X) (tensorOverBase X).obj.left := by
  change IsScalarTower (P X) (Q X) ((Q X) ⊗[P X] B)
  infer_instance

private instance towerPBTensor (X : PolynomialTower A B C) :
    IsScalarTower (P X) B (tensorOverBase X).obj.left := by
  change @IsScalarTower (P X) B ((Q X) ⊗[P X] B) _
    (Algebra.TensorProduct.rightAlgebra (R := P X) (A := Q X) (B := B)).toSMul _
  exact Algebra.TensorProduct.right_isScalarTower

private instance pushoutTensor (X : PolynomialTower A B C) :
    Algebra.IsPushout (P X) B (Q X) (tensorOverBase X).obj.left := by
  exact @TensorProduct.isPushout' (P X) (Q X) B _ _ _ (algebraPQ X) (algebraPB X)

private instance algebraTensorC (X : PolynomialTower A B C) :
    Algebra (tensorOverBase X).obj.left C :=
  algebraToBase (tensorOverBase X)

private instance towerQTensorC (X : PolynomialTower A B C) :
    IsScalarTower (Q X) (tensorOverBase X).obj.left C :=
  IsScalarTower.of_algebraMap_eq fun q ↦ by
    change toC X q = toC X q * algebraMap B C 1
    simp

private def extendScalarsObjIso (M : ModuleCat.{u} B) :
    (ModuleCat.extendScalars (algebraMap B C)).obj M ≅ ModuleCat.of C (C ⊗[B] M) :=
  eqToIso (by
    have h : Module.compHom C (algebraMap B C) = (inferInstance : Module B C) :=
      Module.ext' _ _ fun b c ↦ (Algebra.smul_def b c).symm
    let F (m : Module B C) (hc : @SMulCommClass B C C m.toSMul _) : ModuleCat.{u} C :=
      @ModuleCat.of C _ (@TensorProduct B _ C M _ _ m _) _
        (@TensorProduct.leftModule B C _ _ C M _ _ _ m _ hc)
    change F (Module.compHom C (algebraMap B C))
      (@SMulCommClass.mk B C C (Module.compHom C (algebraMap B C)).toSMul _
        (fun b c x ↦ by
          change algebraMap B C b * (c * x) = c * (algebraMap B C b * x)
          rw [← mul_assoc, mul_comm (algebraMap B C b) c, mul_assoc])) = F _ _
    congr 1)

private theorem extendScalarsObjIso_tmul (M : ModuleCat.{u} B) (c : C) (m : M) :
    (extendScalarsObjIso M).hom.hom (c ⊗ₜ[B, algebraMap B C] m) = c ⊗ₜ[B] m := by
  let F (a : Module B C) (hc : @SMulCommClass B C C a.toSMul _) : ModuleCat.{u} C :=
    @ModuleCat.of C _ (@TensorProduct B _ C M _ _ a _) _
      (@TensorProduct.leftModule B C _ _ C M _ _ _ a _ hc)
  have transport (a₁ a₂ : Module B C)
      (hc₁ : @SMulCommClass B C C a₁.toSMul _)
      (hc₂ : @SMulCommClass B C C a₂.toSMul _)
      (h : a₁ = a₂) (e : F a₁ hc₁ = F a₂ hc₂) :
      (eqToHom e).hom (@TensorProduct.tmul B _ C M _ _ a₁ _ c m) =
        @TensorProduct.tmul B _ C M _ _ a₂ _ c m := by
    subst a₂
    rfl
  have h : Module.compHom C (algebraMap B C) = (inferInstance : Module B C) :=
    Module.ext' _ _ fun b c ↦ (Algebra.smul_def b c).symm
  exact transport (Module.compHom C (algebraMap B C)) (inferInstance : Module B C) _ _ h
    (by congr 1)

private theorem omegaSheafMap_tmul_D_formula {X Y : Algebra.PolynomialOver A B} (f : X ⟶ Y)
    (b : B) (x : X.obj.left) :
    (omegaSheafMap f).hom
      (@TensorProduct.tmul X.obj.left _ B (KaehlerDifferential A X.obj.left) _ _
        (algebraToBase X).toModule _ b (KaehlerDifferential.D A X.obj.left x)) =
      @TensorProduct.tmul Y.obj.left _ B (KaehlerDifferential A Y.obj.left) _ _
        (algebraToBase Y).toModule _ b
          (KaehlerDifferential.D A Y.obj.left (f.hom.left x)) := by
  letI := algebraToBase X
  letI := algebraToBase Y
  letI := algebraOfHom f
  letI := algebraOfHom_isScalarTower f
  letI := toBase_isScalarTower f
  change KaehlerDifferential.tensorMapBaseChange A X.obj.left Y.obj.left B
    (b ⊗ₜ[X.obj.left] KaehlerDifferential.D A X.obj.left x) = _
  rw [KaehlerDifferential.tensorMapBaseChange_tmul, KaehlerDifferential.map_D]
  rfl

private theorem tensorKaehler_ext {R S T M : Type u}
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
    [AddCommGroup M] [Module T M]
    {f g : T ⊗[S] KaehlerDifferential R S →ₗ[T] M}
    (h : ∀ t s, f (t ⊗ₜ[S] KaehlerDifferential.D R S s) =
      g (t ⊗ₜ[S] KaehlerDifferential.D R S s)) : f = g := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simpa only [map_add, hz, hz']
  | tmul t w =>
    have hw : w ∈ Submodule.span S (Set.range (KaehlerDifferential.D R S)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    revert t
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨s, rfl⟩ t
      exact h t s
    · intro t
      simp
    · intro w w' _ _ hw hw' t
      simpa only [TensorProduct.tmul_add, map_add] using congrArg₂ (· + ·) (hw t) (hw' t)
    · intro s w _ hw t
      simpa only [TensorProduct.tmul_smul, TensorProduct.smul_tmul'] using hw (s • t)

variable (A B C)

end Algebra.PolynomialTower
