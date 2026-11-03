/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Under.Basic
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import ReasLib.RingTheory.Algebra.TensorProduct.Map

@[expose] public section

open CategoryTheory Limits
open Algebra.TensorProduct
open scoped TensorProduct

universe u v

noncomputable section

section

variable {A : Type u} [CommRing A]
variable {J : Type v} [SmallCategory J] [IsFiltered J]
variable (F : J ⥤ CommAlgCat.{u} A) [HasColimit F]

/-- Helper for Lemma 10.127.7: the backend `Under`-valued tensor diagram obtained by transporting
the given `A`-algebra diagram through `CommAlgCat ≃ Under` and tensoring with `S`. -/
abbrev tensor_base_change_backend_under_diagram
    (S : Type u) [CommRing S] [Algebra A S] :
    J ⥤ Under (CommRingCat.of S) :=
  F ⋙ (commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙
    CommRingCat.tensorProd (CommRingCat.of A) (CommRingCat.of S)

/-- Helper for Lemma 10.127.7: the tensor transition maps form a functor on the literal tensor
stages. -/
lemma tensor_base_change_diagram_map_id
    (S : Type u) [CommRing S] [Algebra A S] (j : J) :
    CommRingCat.ofHom
        (Algebra.TensorProduct.map (AlgHom.id A S) (F.map (𝟙 j)).hom).toRingHom =
      𝟙 (CommRingCat.of (S ⊗[A] ↑(F.obj j))) := by
  -- Proof comment: tensoring by the identity on the right gives the identity endomorphism.
  ext
  · simp
  · simp

/-- Helper for Lemma 10.127.7: tensor transition maps compose as expected along the filtered
diagram. -/
lemma tensor_base_change_diagram_map_comp
    (S : Type u) [CommRing S] [Algebra A S]
    {j j' j'' : J} (f : j ⟶ j') (g : j' ⟶ j'') :
    CommRingCat.ofHom
        (Algebra.TensorProduct.map (AlgHom.id A S) (F.map (f ≫ g)).hom).toRingHom =
      CommRingCat.ofHom
          (Algebra.TensorProduct.map (AlgHom.id A S) (F.map f).hom).toRingHom ≫
        CommRingCat.ofHom
          (Algebra.TensorProduct.map (AlgHom.id A S) (F.map g).hom).toRingHom := by
  -- Proof comment: base change commutes with composition on the right tensor factor.
  rw [← CommRingCat.ofHom_comp]
  ext
  · simp
  · simp [Functor.map_comp, Algebra.TensorProduct.map_comp]

/-- Helper for Lemma 10.127.7: the literal tensor-stage diagram `j ↦ S ⊗[A] F.obj j`. -/
abbrev tensor_base_change_diagram
    (S : Type u) [CommRing S] [Algebra A S] :
    J ⥤ CommRingCat where
  obj j := CommRingCat.of (S ⊗[A] ↑(F.obj j))
  map f := CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id A S) (F.map f).hom).toRingHom
  map_id := tensor_base_change_diagram_map_id (A := A) (F := F) S
  map_comp := tensor_base_change_diagram_map_comp (A := A) (F := F) S

/-- Helper for Lemma 10.127.7: the backend tensor cocone obtained before replacing the proof-facing
diagram by literal tensor products. -/
abbrev tensor_base_change_backend_under_cocone
    (S : Type u) [CommRing S] [Algebra A S] :
    Cocone (tensor_base_change_backend_under_diagram (A := A) (J := J) F S) :=
  (CommRingCat.tensorProd (CommRingCat.of A) (CommRingCat.of S)).mapCocone <|
    ((commAlgCatEquivUnder (CommRingCat.of A)).functor).mapCocone (colimit.cocone F)

/-- Helper for Lemma 10.127.7: the left tensor inclusion is natural in the stage variable. -/
lemma tensor_base_change_left_natTrans_naturality
    (S : Type u) [CommRing S] [Algebra A S]
    {j j' : J} (f : j ⟶ j') :
    CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[A] ↑(F.obj j)) ≫
      (tensor_base_change_diagram (A := A) (J := J) F S).map f =
        CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[A] ↑(F.obj j')) := by
  -- Proof comment: tensor base change only changes the right factor, so the left inclusion is
  -- preserved by every transition map.
  ext x
  simp [tensor_base_change_diagram]

/-- Helper for Lemma 10.127.7: the left tensor-factor maps into the literal tensor-stage diagram. -/
abbrev tensor_base_change_left_natTrans
    (S : Type u) [CommRing S] [Algebra A S] :
    (Functor.const J).obj (CommRingCat.of S) ⟶ tensor_base_change_diagram (A := A) (J := J) F S :=
  { app := fun j ↦
      CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[A] ↑(F.obj j))
    naturality := fun {_ _} f ↦
      (tensor_base_change_left_natTrans_naturality (A := A) (F := F) S f).symm }

/-- Helper for Lemma 10.127.7: the colimit tensor maps form a cocone on the literal tensor-stage
diagram. -/
lemma tensor_base_change_cocone_naturality
    (S : Type u) [CommRing S] [Algebra A S]
    {j j' : J} (f : j ⟶ j') :
    (tensor_base_change_diagram (A := A) (J := J) F S).map f ≫
        CommRingCat.ofHom
          (Algebra.TensorProduct.map (AlgHom.id A S) (colimit.ι F j').hom).toRingHom =
      CommRingCat.ofHom
        (Algebra.TensorProduct.map (AlgHom.id A S) (colimit.ι F j).hom).toRingHom := by
  -- Proof comment: the cocone relations are preserved by tensoring with the fixed left factor `S`.
  rw [← CommRingCat.ofHom_comp]
  ext
  · simp
  · simp [tensor_base_change_diagram, Algebra.TensorProduct.map_comp]

/-- Helper for Lemma 10.127.7: the literal tensor-stage diagram lifted to the under category via
its common left tensor-factor maps. -/
abbrev tensor_base_change_lifted_under_diagram
    (S : Type u) [CommRing S] [Algebra A S] :
    J ⥤ Under (CommRingCat.of S) :=
  Under.lift
    (tensor_base_change_diagram (A := A) (J := J) F S)
    (tensor_base_change_left_natTrans (A := A) (F := F) S)

end
