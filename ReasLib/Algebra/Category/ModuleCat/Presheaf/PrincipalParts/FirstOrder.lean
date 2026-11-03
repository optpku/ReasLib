/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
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
open PresheafOfModules.DifferentialsConstruction

noncomputable section

universe u v

namespace PresheafOfModules.PrincipalParts.FirstOrder

variable {C : Type u} [Category.{v} C]
variable {O₁ O₂ : Cᵒᵖ ⥤ CommRingCat.{max u v}}

/-- The cotangent tensor presheaf `Ω[O₂/O₁] ⊗[O₂] F`. -/
noncomputable abbrev cotangent (phi : O₁ ⟶ O₂)
    (F : PresheafOfModules (ringPresheaf O₂)) :
    PresheafOfModules (ringPresheaf O₂) :=
  PresheafOfModules.Monoidal.tensorObj (relativeDifferentials' phi) F

set_option backward.isDefEq.respectTransparency false in
private theorem cotangent_app_hom_ext (phi : O₁ ⟶ O₂)
    (F : PresheafOfModules (ringPresheaf O₂)) (X : Cᵒᵖ)
    {N : ModuleCat (O₂.obj X)} {a b : (cotangent phi F).obj X ⟶ N}
    (h : ∀ (s : O₂.obj X) (m : F.obj X),
      a.hom (CommRingCat.KaehlerDifferential.d s ⊗ₜ[O₂.obj X] m) =
        b.hom (CommRingCat.KaehlerDifferential.d s ⊗ₜ[O₂.obj X] m)) : a = b := by
  letI : Algebra (O₁.obj X) (O₂.obj X) :=
    _root_.PrincipalParts.RingHom.algebra (phi.app X).hom
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  apply LinearMap.ext_on_range
    (_root_.KaehlerDifferential.span_range_derivation (R := O₁.obj X) (S := O₂.obj X))
  intro s
  exact LinearMap.ext (h s)

section Functoriality

variable {F G H : PresheafOfModules (ringPresheaf O₂)}

/-- The morphism on cotangent tensor presheaves induced by a module-presheaf morphism. -/
noncomputable abbrev cotangentMap (phi : O₁ ⟶ O₂) (alpha : F ⟶ G) :
    cotangent phi F ⟶ cotangent phi G :=
  PresheafOfModules.Monoidal.tensorHom (𝟙 (relativeDifferentials' phi)) alpha

/-- Cotangent tensor functoriality preserves identity morphisms. -/
@[simp]
theorem cotangentMap_id (phi : O₁ ⟶ O₂) :
    cotangentMap phi (𝟙 F) = 𝟙 (cotangent phi F) := by
  exact MonoidalCategory.id_tensorHom_id (relativeDifferentials' phi) F

/-- Cotangent tensor functoriality preserves composition. -/
@[simp]
theorem cotangentMap_comp (phi : O₁ ⟶ O₂) (alpha : F ⟶ G) (beta : G ⟶ H) :
    cotangentMap phi (alpha ≫ beta) =
      cotangentMap phi alpha ≫ cotangentMap phi beta := by
  exact (MonoidalCategory.tensorHom_comp_tensorHom (𝟙 _) alpha (𝟙 _) beta).symm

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
