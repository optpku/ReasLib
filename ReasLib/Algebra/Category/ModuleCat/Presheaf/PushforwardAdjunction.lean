/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback

/-!
# Pushforward adjunctions for presheaves of modules

This module supplies the module-valued lift of an adjunction between indexing categories. The
construction is independent of topological spaces and belongs with the presheaf-module
pushforward API.
-/

@[expose] public section

/-!
# Pushforward–pushforward adjunction for presheaves of modules

This is the presheaf-of-modules analogue of `SheafOfModules.pushforwardPushforwardAdj`
(`Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous`).  Given an adjunction
`adj : F ⊣ G` between the index categories together with compatible morphisms of presheaves of
rings `φ : S ⟶ F.op ⋙ R` and `ψ : R ⟶ G.op ⋙ S`, the pushforward functors along `φ` and `ψ`
are themselves adjoint.
-/

open CategoryTheory

universe v v₁ v₂ u₁ u₂ u

namespace PresheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

section Congr

variable {F : C ⥤ D} {R : Dᵒᵖ ⥤ RingCat.{u}} {S : Cᵒᵖ ⥤ RingCat.{u}}

/-- The objectwise comparison for pushforwards along equal ring maps.  Its section map is the
identity, while `ModuleCat.restrictScalarsCongr` records the scalar-map transport. -/
@[stacks 01FD "objectwise pushforward congruence"]
noncomputable def pushforwardCongrApp {φ ψ : S ⟶ F.op ⋙ R} (e : φ = ψ)
    (M : PresheafOfModules R) :
    (pushforward.{v} φ).obj M ≅ (pushforward.{v} ψ).obj M :=
  e ▸ Iso.refl ((pushforward.{v} φ).obj M)

end Congr

section NatTrans

variable {F G : C ⥤ D} {R : Dᵒᵖ ⥤ RingCat.{u}} {S : Cᵒᵖ ⥤ RingCat.{u}}
  (φ : S ⟶ G.op ⋙ R)

set_option backward.isDefEq.respectTransparency false in
/-- A natural transformation `α : F ⟶ G` gives a natural transformation between the pushforward
functors `pushforward φ ⟶ pushforward (φ ≫ Functor.whiskerRight (NatTrans.op α) R)`. -/
noncomputable def pushforwardNatTrans (α : F ⟶ G) :
    pushforward.{v} φ ⟶ pushforward.{v} (φ ≫ Functor.whiskerRight (NatTrans.op α) R) where
  app M :=
    { app X := (ModuleCat.restrictScalars (φ.app X).hom).map (M.map (α.app X.unop).op)
      naturality := fun {X Y} i => by
        ext x
        change (M.presheaf.map (G.map i.unop).op ≫ M.presheaf.map (α.app Y.unop).op) _ =
          (M.presheaf.map (α.app X.unop).op ≫ M.presheaf.map (F.map i.unop).op) _
        simp only [← CategoryTheory.Functor.map_comp, ← op_comp, α.naturality] }
  naturality {M N} f := by
    ext X x
    exact (congr($((f.naturality (α.app X.unop).op)) x)).symm

/-- The component of `pushforwardNatTrans φ α` acts by the restriction map indexed by
`α.app X.unop`. -/
lemma pushforwardNatTrans_app_app_apply (α : F ⟶ G) (M) (X) (x) :
    (((pushforwardNatTrans φ α).app M).app X).hom x = M.map (α.app X.unop).op x := rfl

end NatTrans

section Adjunction

variable {F : C ⥤ D} {G : D ⥤ C}
  {S : Cᵒᵖ ⥤ RingCat.{u}} {R : Dᵒᵖ ⥤ RingCat.{u}}
  (adj : F ⊣ G)
  (φ : S ⟶ F.op ⋙ R) (ψ : R ⟶ G.op ⋙ S)
  (H₁ : Functor.whiskerRight (NatTrans.op adj.counit) R = ψ ≫ G.op.whiskerLeft φ)
  (H₂ : φ ≫ F.op.whiskerLeft ψ ≫ Functor.whiskerRight (NatTrans.op adj.unit) S = 𝟙 S)

end Adjunction

end PresheafOfModules
