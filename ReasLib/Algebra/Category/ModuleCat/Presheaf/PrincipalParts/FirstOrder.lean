/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.PrincipalParts
public import ReasLib.Algebra.Module.PrincipalParts.RingHom.FirstOrder

/-!
# The first principal-parts sequence for module presheaves

This file constructs the first principal-parts sequence for a morphism of commutative-ring
presheaves.  It is independent of a Grothendieck topology: the sheaf-level sequence is obtained
by applying module sheafification to this owner.
-/

@[expose] public section

open CategoryTheory
open PresheafOfModulesOfCommRing.DifferentialsConstruction

noncomputable section

universe u v

namespace PresheafOfModules.PrincipalParts.FirstOrder

variable {C : Type u} [Category.{v} C]
variable {O₁ O₂ : Cᵒᵖ ⥤ CommRingCat.{max u v}}

/-- The cotangent tensor presheaf `Ω[O₂/O₁] ⊗[O₂] F`. -/
noncomputable abbrev cotangent (phi : O₁ ⟶ O₂)
    (F : PresheafOfModules (ringPresheaf O₂)) :
    PresheafOfModules (ringPresheaf O₂) :=
  PresheafOfModulesOfCommRing.Monoidal.tensorObj (relativeDifferentials' phi) F

private theorem cotangent_app_hom_ext (phi : O₁ ⟶ O₂)
    (F : PresheafOfModules (ringPresheaf O₂)) (X : Cᵒᵖ)
    {N : ModuleCat (O₂.obj X)} {a b : (cotangent phi F).obj X ⟶ N}
    (h : ∀ (s : O₂.obj X) (m : F.obj X),
      a.hom (CommRingCat.KaehlerDifferential.d (f := phi.app X) s ⊗ₜ[O₂.obj X] m) =
        b.hom (CommRingCat.KaehlerDifferential.d (f := phi.app X) s ⊗ₜ[O₂.obj X] m)) : a = b := by
  let K := CommRingCat.KaehlerDifferential (phi.app X)
  let FX : ModuleCat (O₂.obj X) := F.obj X
  let a' : TensorProduct (O₂.obj X) K FX →ₗ[O₂.obj X] N := a.hom
  let b' : TensorProduct (O₂.obj X) K FX →ₗ[O₂.obj X] N := b.hom
  let L := ModuleCat.of (O₂.obj X) (FX →ₗ[O₂.obj X] N)
  have hBundled : (ModuleCat.ofHom (TensorProduct.curry a') : K ⟶ L) =
      ModuleCat.ofHom (TensorProduct.curry b') := by
    refine CommRingCat.KaehlerDifferential.ext (f := phi.app X) ?_
    intro s
    change TensorProduct.curry a' (CommRingCat.KaehlerDifferential.d (f := phi.app X) s) =
      TensorProduct.curry b' (CommRingCat.KaehlerDifferential.d (f := phi.app X) s)
    refine LinearMap.ext fun m => ?_
    let ds : K := CommRingCat.KaehlerDifferential.d (f := phi.app X) s
    calc
      TensorProduct.curry a' ds m = a' (ds ⊗ₜ[O₂.obj X] m) :=
        TensorProduct.curry_apply a' ds m
      _ = b' (ds ⊗ₜ[O₂.obj X] m) := h s m
      _ = TensorProduct.curry b' ds m := (TensorProduct.curry_apply b' ds m).symm
  have hCurry : TensorProduct.curry a' = TensorProduct.curry b' :=
    congrArg (fun f : K ⟶ L => f.hom) hBundled
  apply ModuleCat.hom_ext
  change a' = b'
  exact TensorProduct.curry_injective hCurry

section Functoriality

variable {F G H : PresheafOfModules (ringPresheaf O₂)}

/-- The morphism on cotangent tensor presheaves induced by a module-presheaf morphism. -/
noncomputable abbrev cotangentMap (phi : O₁ ⟶ O₂) (alpha : F ⟶ G) :
    cotangent phi F ⟶ cotangent phi G :=
  PresheafOfModulesOfCommRing.Monoidal.tensorHom (𝟙 (relativeDifferentials' phi)) alpha

/-- Cotangent tensor functoriality preserves identity morphisms. -/
@[simp]
theorem cotangentMap_id (phi : O₁ ⟶ O₂) :
    cotangentMap phi (𝟙 F) = 𝟙 (cotangent phi F) := by
  exact MonoidalCategory.id_tensorHom_id (C := PresheafOfModulesOfCommRing O₂)
    (relativeDifferentials' phi) F

/-- Cotangent tensor functoriality preserves composition. -/
@[simp]
theorem cotangentMap_comp (phi : O₁ ⟶ O₂) (alpha : F ⟶ G) (beta : G ⟶ H) :
    cotangentMap phi (alpha ≫ beta) =
      cotangentMap phi alpha ≫ cotangentMap phi beta := by
  simpa only [Category.id_comp] using!
    (MonoidalCategory.tensorHom_comp_tensorHom (C := PresheafOfModulesOfCommRing O₂)
      (𝟙 (relativeDifferentials' phi)) alpha (𝟙 (relativeDifferentials' phi)) beta).symm

/-- Tensoring with the relative-differentials presheaf defines an endofunctor on module
presheaves. -/
noncomputable def cotangentFunctor (phi : O₁ ⟶ O₂) :
    PresheafOfModules (ringPresheaf O₂) ⥤ PresheafOfModules (ringPresheaf O₂) where
  obj F := cotangent phi F
  map alpha := cotangentMap phi alpha
  map_id _ := cotangentMap_id phi
  map_comp alpha beta := cotangentMap_comp phi alpha beta

end Functoriality

end PresheafOfModules.PrincipalParts.FirstOrder
