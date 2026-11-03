/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Basic
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Presheaf
public import ReasLib.CategoryTheory.Fibered.Pushforward.InGroupoids
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Stackification
public import stacks_project.Chap78.Lemma_78_28_1_InverseImage
public import stacks_project.Chap78.«78_20_0_1_Points»

/-!
# Quotient stacks of groupoids in algebraic spaces

The prestack `[U/_p R]` is the co-Grothendieck projection of the groupoid-valued
points functor. On a contained site this is formed from sheaf-valued points; `[U/R]`
is its stackification. The large-site prestack `u_p[U/_p R]` is the pushforward of
that small-site prestack along `slicePost ι S`. The quotient stack `[f⁻¹U/f⁻¹R]` is
the stackification of the inverse-image groupoid, not of this pushforward.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits
open Functor.IsFibered.InGroupoids.Stackification
open Opposite Pseudofunctor.CoGrothendieck

noncomputable section

universe u uC

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

variable {C : Type uC} [Category.{u} C] (ι : C ⥤ Scheme.{u})
variable (J : GrothendieckTopology C) (S : C)
variable [ι.Full] [ι.Faithful] [J.Subcanonical]
variable [PreservesLimitsOfShape WalkingCospan ι]
variable [(slicePost ι S).IsContinuous (J.over S) (Scheme.fppfTopology.over (ι.obj S))]
variable [HasWeakSheafify (Scheme.fppfTopology.over (ι.obj S)) (Type u)]
variable [∀ P : (Over S)ᵒᵖ ⥤ Type u, (slicePost ι S).op.HasLeftKanExtension P]
variable [PreservesFiniteLimits
  ((slicePost ι S).sheafPullback (Type u) (J.over S)
    (Scheme.fppfTopology.over (ι.obj S)))]
variable [HasPullbacks (Sheaf (J.over S) (Type u))]

variable {ι J S}

/-- A morphism between two sheaf-valued points of a groupoid on a contained site. -/
structure SlicePointHom (G : GroupoidOnSlice ι J S) {T : Over S}
    (x y : G.U.sheaf.obj.obj (op T)) where
  /-- The underlying sheaf-valued arrow. -/
  arrow : G.R.sheaf.obj.obj (op T)
  /-- The arrow has source `x`. -/
  source : (Sheaf.homEquiv G.s).app (op T) arrow = x
  /-- The arrow has target `y`. -/
  target : (Sheaf.homEquiv G.t).app (op T) arrow = y

variable (ι) (J) (S)

variable [HasPullbacks (Over S)] [HasEqualizers (Over S)]
variable [PreservesLimitsOfShape WalkingCospan (slicePost ι S)]
variable [PreservesLimitsOfShape WalkingParallelPair (slicePost ι S)]

end AlgebraicGeometry.GroupoidAlgebraicSpace
