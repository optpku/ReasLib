/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.DescentObjects
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.OppositeLocallyDiscrete
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.LocalMorphisms
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Choice.Basic
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Coherence
public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Basic

/-!
# Actual inverse data in the groupoid stackification

Original groupoid-fibration witnesses provide the inverse Cartesian factors of
local components. Descent morphisms are inverted componentwise on their actual
common cover before passing to quotient classes.
-/

@[expose] public section

open CategoryTheory Opposite GrothendieckTopology

noncomputable section

universe u v uX vX uF vF

namespace CategoryTheory.Functor.StackificationConstruction

variable {C : Type u} [Category.{v} C] {X : Type uX} [Category.{vX} X]
variable (J : GrothendieckTopology C) (p : X ⥤ C) (χ : p.Cleavage)

/-- Original groupoid-fibration data give the actual strong certificate at any
displayed lift, using the implemented native fibre construction. -/
theorem originalStrong (hG : Functor.IsFibered.InGroupoids p)
    {a b : X} {R S : C} (f : R ⟶ S) (φ : a ⟶ b) (hφ : p.IsHomLift f φ) :
    p.IsStronglyCartesian f φ := by
  cases hφ
  exact @Functor.IsFibered.isStronglyCartesian_of_isCartesian C X _ _ p hG.toIsFibered
    _ _ (p.map φ) _ _ φ (hG.all_isCartesian φ)

/-- Evaluating the quotient representative preserves its displayed lift. -/
theorem separatedRepresentativeLift {a b : Separated J p χ} {R S : C}
    (f : R ⟶ S) (τ : a ⟶ b) (hτ : (Separated.projection J p χ).IsHomLift f τ) :
    p.IsHomLift f (Quotient.out τ) := by
  have h := congrArg ((Separated.projection J p χ).map) (Quotient.out_eq τ)
  change p.map (Quotient.out τ) = (Separated.projection J p χ).map τ at h
  letI := hτ
  exact IsHomLift.of_fac' p f _
    (IsHomLift.domain_eq (Separated.projection J p χ) f τ)
    (IsHomLift.codomain_eq (Separated.projection J p χ) f τ)
    (h.trans (IsHomLift.fac' (Separated.projection J p χ) f τ))

private theorem separatedMapLift {a b : X} {R S : C}
    (f : R ⟶ S) (φ : a ⟶ b) (hφ : p.IsHomLift f φ) :
    (Separated.projection J p χ).IsHomLift f ((Separated.ofOriginal J p χ).map φ) := by
  cases hφ
  change (Separated.projection J p χ).IsHomLift
    ((Separated.projection J p χ).map ((Separated.ofOriginal J p χ).map φ))
    ((Separated.ofOriginal J p χ).map φ)
  exact Functor.IsHomLift.map _

end CategoryTheory.Functor.StackificationConstruction

namespace CategoryTheory.Functor.StackificationConstruction.DescentCompletion

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vF, uF})
variable [∀ U, IsGroupoid (F.obj U)]

end CategoryTheory.Functor.StackificationConstruction.DescentCompletion

namespace CategoryTheory.Functor.StackificationConstruction

variable {C : Type u} [Category.{v} C] {X : Type uX} [Category.{vX} X]
variable (J : GrothendieckTopology C) (p : X ⥤ C) (χ : p.Cleavage)

end CategoryTheory.Functor.StackificationConstruction
