/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Target.Basic

/-!
# The category of finite-cover saturation targets

This file owns source-free target refinements, their finite-cover request API,
identity and composition, and the resulting category instance.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v q r r' r'' r''' w'

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
namespace OrderedRefinement
namespace Saturation
namespace Target

variable {C : Type u} [Category.{v} C]
variable [LocallySmall.{q} C]
variable {J : GrothendieckTopology C}

/-- A source-free finite-cover refinement between two saturation targets. -/
structure Hom
    (A : Target.{u, v, q, r} C)
    (B : Target.{u, v, q, r'} C) where
  /-- The ordered refinement of the two target systems. -/
  refinement : OrderedRefinement A.diagram B.diagram

namespace Hom

variable {A : Target.{u, v, q, r} C}
variable {B : Target.{u, v, q, r'} C}
variable {D : Target.{u, v, q, r''} C}
variable {E : Target.{u, v, q, r'''} C}

/-- The ordered refinement carried by a target morphism. -/
abbrev toRefinement (f : Hom A B) : OrderedRefinement A.diagram B.diagram :=
  f.refinement

namespace mapRequest

end mapRequest

/-- The identity target refinement. -/
noncomputable def id (A : Target.{u, v, q, r} C) : Hom A A where
  refinement := OrderedRefinement.id A.diagram

/-- Compose source-free target refinements. -/
noncomputable def comp (f : Hom A B) (g : Hom B D) : Hom A D where
  refinement := f.toRefinement.comp g.toRefinement

namespace id

/-- The ordered refinement underlying an identity target morphism is the identity
refinement. -/
@[simp]
theorem toRefinement (A : Target.{u, v, q, r} C) :
    (id A).toRefinement = OrderedRefinement.id A.diagram := rfl

end id

namespace comp

/-- The ordered refinement underlying a composite target morphism is the composite of the
underlying refinements. -/
@[simp]
theorem toRefinement (f : Hom A B) (g : Hom B D) :
    (comp f g).toRefinement = f.toRefinement.comp g.toRefinement := rfl

end comp

/-- Target refinements are determined by their ordered refinement. -/
@[ext]
theorem ext {f g : Hom A B} (h_refinement : f.toRefinement = g.toRefinement) : f = g := by
  cases f
  cases g
  cases h_refinement
  rfl

namespace id

end id

namespace comp

end comp

/-- Composing an identity target refinement on the left leaves a refinement unchanged. -/
theorem id_comp (f : Hom A B) : comp (id A) f = f := by
  apply ext
  apply congrArg (OrderedRefinement.mk f.toRefinement.embedding)
  apply Iso.ext
  apply NatTrans.ext
  funext i
  change 𝟙 _ ≫ f.toRefinement.restrictionIso.hom.app i ≫ 𝟙 _ =
    f.toRefinement.restrictionIso.hom.app i
  simp only [Category.id_comp, Category.comp_id]

/-- Composing an identity target refinement on the right leaves a refinement unchanged. -/
theorem comp_id (f : Hom A B) : comp f (id B) = f := by
  apply ext
  apply congrArg (OrderedRefinement.mk f.toRefinement.embedding)
  apply Iso.ext
  apply NatTrans.ext
  funext i
  change f.toRefinement.restrictionIso.hom.app i ≫ 𝟙 _ ≫ 𝟙 _ =
    f.toRefinement.restrictionIso.hom.app i
  simp only [Category.comp_id]

/-- Composition of source-free target refinements is associative. -/
theorem comp_assoc (f : Hom A B) (g : Hom B D) (h : Hom D E) :
    comp (comp f g) h = comp f (comp g h) := by
  apply ext
  apply congrArg (OrderedRefinement.mk
    ((f.toRefinement.embedding.comp g.toRefinement.embedding).comp h.toRefinement.embedding))
  apply Iso.ext
  apply NatTrans.ext
  funext i
  let a := f.toRefinement.restrictionIso.hom.app i
  let b := g.toRefinement.restrictionIso.hom.app
    (op (f.toRefinement.embedding i.unop))
  let c := h.toRefinement.restrictionIso.hom.app
    (op (g.toRefinement.embedding (f.toRefinement.embedding i.unop)))
  change (a ≫ b ≫ 𝟙 _) ≫ c ≫ 𝟙 _ = a ≫ (b ≫ c ≫ 𝟙 _) ≫ 𝟙 _
  calc
    (a ≫ b ≫ 𝟙 _) ≫ c ≫ 𝟙 _ = (a ≫ b) ≫ c ≫ 𝟙 _ :=
      congrArg (fun d => (a ≫ d) ≫ c ≫ 𝟙 _) (Category.comp_id b)
    _ = (a ≫ b) ≫ c :=
      congrArg (fun d => (a ≫ b) ≫ d) (Category.comp_id c)
    _ = a ≫ b ≫ c := Category.assoc a b c
    _ = a ≫ b ≫ c ≫ 𝟙 _ :=
      congrArg (fun d => a ≫ b ≫ d) (Category.comp_id c).symm
    _ = a ≫ (b ≫ c ≫ 𝟙 _) ≫ 𝟙 _ :=
      congrArg (fun d => a ≫ d) (Category.comp_id (b ≫ c ≫ 𝟙 _)).symm

end Hom

/-- Saturation targets in one index universe form a category under source-free refinements. -/
noncomputable instance instCategory :
    Category (Target.{u, v, q, r} C) where
  Hom A B := Hom A B
  id A := Hom.id A
  comp f g := Hom.comp f g
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.comp_assoc

end Target
end Saturation
end OrderedRefinement
end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
