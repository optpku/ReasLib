/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Localization.Construction
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Definition
public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Presheaf
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Existence
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Stackification
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Existence
public import stacks_project.Chap66.Definition_66_4_1_Points
public import stacks_project.Chap78.Lemma_78_28_1_InverseImage
public import stacks_project.Chap78.Lemma_78_28_1_Quotient

/-!
# Change-of-big-site comparison for quotient stacks

The proof of Lemma 78.28.1 constructs an explicit cartesian functor
`u_p[U/_p R] ⟶ [f⁻¹U/_p f⁻¹R]` by `(T', φ, x) ↦ x ∘ φ`. Stackifying that functor
against the 04WR comparison `u_p[U/_p R] ⟶ f⁻¹[U/R]` yields a morphism
`f⁻¹[U/R] ⟶ [f⁻¹U/f⁻¹R]` of stacks in groupoids over `(Sch'/S)_fppf`. The book
arrow `[f⁻¹U/f⁻¹R] ⟶ f⁻¹[U/R]` is the quasi-inverse of this displayed morphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.GroupoidAlgebraicSpace CategoryTheory.Limits Opposite
open Functor.IsFibered.InGroupoids.Stackification
open CategoryTheory.Pseudofunctor.CoGrothendieck

noncomputable section

universe u uC w

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

variable {C : Type uC} [Category.{u} C] (ι : C ⥤ Scheme.{u})
variable (J : GrothendieckTopology C) (S : C)
variable [ι.Full] [ι.Faithful] [J.Subcanonical]
variable [PreservesLimitsOfShape WalkingCospan ι]
variable [(slicePost ι S).IsContinuous (J.over S) (Scheme.fppfTopology.over (ι.obj S))]
variable [(slicePost ι S).IsCocontinuous (J.over S) (Scheme.fppfTopology.over (ι.obj S))]
variable [HasWeakSheafify (Scheme.fppfTopology.over (ι.obj S)) (Type u)]
variable [∀ P : (Over S)ᵒᵖ ⥤ Type u, (slicePost ι S).op.HasLeftKanExtension P]
variable [PreservesFiniteLimits
  ((slicePost ι S).sheafPullback (Type u) (J.over S)
    (Scheme.fppfTopology.over (ι.obj S)))]
variable [HasPullbacks (Sheaf (J.over S) (Type u))]
variable [HasPullbacks (Over S)] [HasEqualizers (Over S)]
variable [PreservesLimitsOfShape WalkingCospan (slicePost ι S)]
variable [PreservesLimitsOfShape WalkingParallelPair (slicePost ι S)]
variable [Small.{w} (Over (ι.obj S))]

end AlgebraicGeometry.GroupoidAlgebraicSpace
