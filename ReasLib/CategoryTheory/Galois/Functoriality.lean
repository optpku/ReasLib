/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Galois.Equivalence
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.CategoryTheory.Action.Finite.Forget
public import ReasLib.CategoryTheory.Galois.Equivalence
public import ReasLib.CategoryTheory.Galois.InducedHom

/-!
# Functors of Galois categories from continuous homomorphisms

For Galois categories `C` and `C'` with fiber functors `F` and `F'`, a continuous
homomorphism `Aut F' → Aut F` induces a functor `C ⥤ C'`. The construction uses
the equivalences with finite continuous actions of the respective automorphism
groups and restricts the action along the homomorphism.

Restriction of the action preserves the underlying finite set. The resulting
comparison, `fiberIsoOfContinuousHom`, identifies the induced functor followed
by `F'` with `F` by a natural isomorphism.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory
open scoped FintypeCatDiscrete

universe u v u' v' w uG

namespace CategoryTheory.PreGaloisCategory

variable {C : Type u} [Category.{v} C] [GaloisCategory C]
variable {C' : Type u'} [Category.{v'} C'] [GaloisCategory C']
variable (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
variable (F' : C' ⥤ FintypeCat.{w}) [FiberFunctor F']

/-- The functor associated to a continuous homomorphism `h : Aut F' →ₜ* Aut F`,
obtained by restriction of scalars and the Galois-category equivalences. -/
noncomputable def functorOfContinuousHomCore (h : ContinuousMonoidHom (Aut F') (Aut F)) :
    C ⥤ C' :=
  functorToContAction F ⋙ ContAction.res FintypeCat h ⋙ (functorToContAction F').inv

/-- The underlying finite-set functor of finite continuous `G`-sets. -/
def forgetContAction (G : Type uG) [Monoid G] [TopologicalSpace G] :
    ContAction FintypeCat.{w} G ⥤ FintypeCat.{w} :=
  ObjectProperty.ι _ ⋙ forget₂ _ FintypeCat

/-- The fibre functor `F'` is naturally isomorphic to the underlying-set functor
of its finite continuous action realization. -/
def fiberIso_functorToContAction :
    F' ≅ functorToContAction F' ⋙ forgetContAction (Aut F') :=
  NatIso.ofComponents (fun X ↦ Iso.refl (F'.obj X)) fun f ↦ by
    change F'.map f ≫ 𝟙 _ = 𝟙 _ ≫ F'.map f
    simp

/-- Restriction of scalars preserves the underlying finite set. -/
def res_comp_forgetContAction (h : ContinuousMonoidHom (Aut F') (Aut F)) :
    ContAction.res FintypeCat h ⋙ forgetContAction (Aut F') ≅
      forgetContAction (Aut F) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
    change f.hom.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.hom
    simp

/-- The action realization of `F` followed by the underlying-set functor recovers `F`. -/
def functorToContAction_comp_forget :
    functorToContAction F ⋙ forgetContAction (Aut F) ≅ F :=
  NatIso.ofComponents (fun X ↦ Iso.refl (F.obj X)) fun f ↦ by
    change F.map f ≫ 𝟙 _ = 𝟙 _ ≫ F.map f
    simp

/-- The inverse action equivalence identifies `F'` with the underlying-set functor. -/
noncomputable def inv_comp_fiberIso_functorToContAction :
    (functorToContAction F').inv ⋙ F' ≅ forgetContAction (Aut F') :=
  isoWhiskerLeft (functorToContAction F').inv (fiberIso_functorToContAction F') ≪≫
    Equivalence.invFunIdAssoc (functorToContAction F').asEquivalence (forgetContAction (Aut F'))

/-- The fibre comparison associated to a continuous homomorphism. -/
noncomputable def fiberIsoOfContinuousHom (h : ContinuousMonoidHom (Aut F') (Aut F)) :
    functorOfContinuousHomCore F F' h ⋙ F' ≅ F :=
  (associator (functorToContAction F ⋙ ContAction.res FintypeCat h)
      (functorToContAction F').inv F').symm ≪≫
    isoWhiskerLeft (functorToContAction F ⋙ ContAction.res FintypeCat h)
      (inv_comp_fiberIso_functorToContAction F') ≪≫
    associator (functorToContAction F) (ContAction.res FintypeCat h)
      (forgetContAction (Aut F')) ≪≫
    isoWhiskerLeft (functorToContAction F) (res_comp_forgetContAction F F' h) ≪≫
    functorToContAction_comp_forget F

/-- The canonical converse functor associated to a continuous homomorphism. -/
noncomputable def functorOfContinuousHom (h : ContinuousMonoidHom (Aut F') (Aut F)) : C ⥤ C' :=
  functorOfContinuousHomCore F F' h

end CategoryTheory.PreGaloisCategory
