/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Sites.Cofiltered.Basic

/-!
# Explicit colimit categories of cofiltered site diagrams

This file owns the categorical colimit model attached to a
`CofilteredSiteDiagram`.  It is deliberately independent of the generated
colimit topology and of Chapter 7: the carrier is the quotient of stage
objects by common lowering, and its morphisms are the corresponding quotient
of stage morphisms.  The site-level construction belongs in a layer importing
this one.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open Opposite

universe uI uC vC

namespace CategoryTheory

namespace CofilteredSiteDiagram

variable (S : CofilteredSiteDiagram.{uI, uC, vC})

section TransitionCalculus

/-- A cospan in the cofiltered indexing category admits a commuting common lowering. -/
theorem exists_span {j k₁ k₂ : S.I} (f : k₁ ⟶ j) (g : k₂ ⟶ j) :
    ∃ (m : S.I) (u : m ⟶ k₁) (v : m ⟶ k₂), u ≫ f = v ≫ g :=
  IsCofiltered.cospan f g

/-- Object-level composition for the transition functors of a cofiltered site diagram. -/
theorem stageFunctor_obj_comp {i j k : S.I} (a : j ⟶ i) (b : k ⟶ j) (X : S.stage i) :
    (S.stageFunctor b).obj ((S.stageFunctor a).obj X) =
      (S.stageFunctor (b ≫ a)).obj X :=
  (congrArg (fun f => f.toFunctor.obj X) (S.diagram.map_comp a.op b.op)).symm

/-- Object-level identity for the transition functors of a cofiltered site diagram. -/
theorem stageFunctor_obj_id {i : S.I} (X : S.stage i) :
    (S.stageFunctor (𝟙 i)).obj X = X :=
  congrArg (fun f => f.toFunctor.obj X) (S.diagram.map_id (op i))

end TransitionCalculus

section ArrowCalculus

variable {C : Type*} [Category C]

end ArrowCalculus

section Objects

/-- A raw object representative in a cofiltered colimit category. -/
structure ObjRep where
  /-- The index of the stage presenting the object. -/
  idx : S.I
  /-- The object at that stage. -/
  obj : S.stage idx

/-- Object representatives are equivalent when they become equal after a common lowering. -/
def objRel (p q : S.ObjRep) : Prop :=
  ∃ (k : S.I) (a : k ⟶ p.idx) (b : k ⟶ q.idx),
    (S.stageFunctor a).obj p.obj = (S.stageFunctor b).obj q.obj

/-- Common lowering relates an object representative to itself. -/
theorem objRel_refl (p : S.ObjRep) : S.objRel p p :=
  ⟨p.idx, 𝟙 p.idx, 𝟙 p.idx, rfl⟩

/-- Common lowering is symmetric on object representatives. -/
theorem objRel_symm {p q : S.ObjRep} (h : S.objRel p q) : S.objRel q p := by
  obtain ⟨k, a, b, hab⟩ := h
  exact ⟨k, b, a, hab.symm⟩

/-- Common lowering is transitive on object representatives. -/
theorem objRel_trans {p q r : S.ObjRep} (h₁ : S.objRel p q) (h₂ : S.objRel q r) :
    S.objRel p r := by
  obtain ⟨k₁, a₁, b₁, hab₁⟩ := h₁
  obtain ⟨k₂, a₂, b₂, hab₂⟩ := h₂
  obtain ⟨m, u, v, huv⟩ := S.exists_span b₁ a₂
  refine ⟨m, u ≫ a₁, v ≫ b₂, ?_⟩
  calc
    (S.stageFunctor (u ≫ a₁)).obj p.obj =
        (S.stageFunctor u).obj ((S.stageFunctor a₁).obj p.obj) :=
      (S.stageFunctor_obj_comp a₁ u p.obj).symm
    _ = (S.stageFunctor u).obj ((S.stageFunctor b₁).obj q.obj) :=
      congrArg (S.stageFunctor u).obj hab₁
    _ = (S.stageFunctor (u ≫ b₁)).obj q.obj := S.stageFunctor_obj_comp b₁ u q.obj
    _ = (S.stageFunctor (v ≫ a₂)).obj q.obj :=
      congrArg (fun f => (S.stageFunctor f).obj q.obj) huv
    _ = (S.stageFunctor v).obj ((S.stageFunctor a₂).obj q.obj) :=
      (S.stageFunctor_obj_comp a₂ v q.obj).symm
    _ = (S.stageFunctor v).obj ((S.stageFunctor b₂).obj r.obj) :=
      congrArg (S.stageFunctor v).obj hab₂
    _ = (S.stageFunctor (v ≫ b₂)).obj r.obj := S.stageFunctor_obj_comp b₂ v r.obj

/-- The setoid of object representatives under common lowering. -/
instance objSetoid : Setoid (S.ObjRep) :=
  ⟨S.objRel, S.objRel_refl, S.objRel_symm, S.objRel_trans⟩

/-- Lemma 7.18.2 (09YL): the explicit colimit category's objects are stage objects modulo
common lowering. -/
@[stacks 09YL]
def ColimitCategory : Type max uI uC :=
  _root_.Quotient S.objSetoid

/-- The canonical image of a stage object in the explicit colimit category. -/
def ιObj (i : S.I) (X : S.stage i) : S.ColimitCategory :=
  _root_.Quotient.mk _ ⟨i, X⟩

end Objects

section Homs

variable {S}

/-- A raw morphism representative between two objects of the explicit colimit category. -/
structure HomRep (x y : S.ColimitCategory) where
  /-- The index of the presenting stage. -/
  idx : S.I
  /-- The presenting source object. -/
  src : S.stage idx
  /-- The presenting target object. -/
  tgt : S.stage idx
  /-- The presenting stage morphism. -/
  hom : src ⟶ tgt
  /-- The source presentation. -/
  hsrc : S.ιObj idx src = x
  /-- The target presentation. -/
  htgt : S.ιObj idx tgt = y

/-- Morphism representatives are equivalent when their lowerings have equal arrow images. -/
def homRel {x y : S.ColimitCategory} (r₁ r₂ : HomRep x y) : Prop :=
  ∃ (k : S.I) (a : k ⟶ r₁.idx) (b : k ⟶ r₂.idx),
    Arrow.mk ((S.stageFunctor a).map r₁.hom) = Arrow.mk ((S.stageFunctor b).map r₂.hom)

end Homs

section Composition

variable {S}

/-- Data for composing two stage morphism representatives after lowering their middle objects. -/
structure CompData {x y z : S.ColimitCategory} (r : HomRep x y) (s : HomRep y z) where
  /-- The common lower stage. -/
  idx : S.I
  /-- The lowering map for the first representative. -/
  toFst : idx ⟶ r.idx
  /-- The lowering map for the second representative. -/
  toSnd : idx ⟶ s.idx
  /-- The identification of the lowered middle objects. -/
  glue : (S.stageFunctor toFst).obj r.tgt = (S.stageFunctor toSnd).obj s.src

/-- A choice of composition data, obtained from the equality of the middle
colimit presentations. -/
noncomputable def CompData.some {x y z : S.ColimitCategory} (r : HomRep x y)
    (s : HomRep y z) : CompData r s :=
  let h : ∃ (k : S.I) (a : k ⟶ r.idx) (b : k ⟶ s.idx),
      (S.stageFunctor a).obj r.tgt = (S.stageFunctor b).obj s.src :=
    _root_.Quotient.exact (r.htgt.trans s.hsrc.symm)
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec⟩

end Composition

section CategoryInstance

variable {S}

/-- The representative chosen for the identity of a colimit object. -/
noncomputable def idRep (x : S.ColimitCategory) : HomRep x x :=
  ⟨(_root_.Quotient.exists_rep x).choose.idx, (_root_.Quotient.exists_rep x).choose.obj,
    (_root_.Quotient.exists_rep x).choose.obj, 𝟙 (_root_.Quotient.exists_rep x).choose.obj,
    (_root_.Quotient.exists_rep x).choose_spec, (_root_.Quotient.exists_rep x).choose_spec⟩

variable (S)

end CategoryInstance

section Interface

variable {S}

end Interface

section Cocone

end Cocone

section Descent

variable {S}

end Descent

end CofilteredSiteDiagram

end CategoryTheory
