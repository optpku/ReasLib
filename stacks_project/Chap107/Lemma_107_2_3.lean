/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap98.Definition_98_13_1_Versal
public import stacks_project.Chap98.Lemma_98_8_1
public import stacks_project.Chap100.Lemma_100_4_1_FieldValuedPoint
public import stacks_project.Chap101.Lemma_101_17_5_LocallyOfFiniteType
public import stacks_project.Chap107.Situation_107_2_1_Instances
public import ReasLib.AlgebraicGeometry.AlgebraicStack.FieldValuedPoint.Fiber
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Deformation
import StacksCheckRecall

/-!
# Deformation categories at finite-type field-valued points

In Situation 107.2.1, the predeformation functor `ℱ_{X, k, x0}` attached to a
finite-type field-valued point is a deformation category, and both its tangent
space and its infinitesimal automorphism space are finite-dimensional over `k`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor ArtinianLocalAlgCat
open FiberedCategoryOver.Groupoids
open scoped Bicategory BasedFunctor

noncomputable section

universe u

section Evaluation

variable {S : Scheme.{u}} {X : GroupoidsOver S}

end Evaluation

namespace AlgebraicGeometry.GroupoidsOver.Predeformation

variable {S : Scheme.{u}} [IsLocallyNoetherian S] {X : GroupoidsOver S}

    {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ] 
     (openImmersion : Spec (CommRingCat.of Λ) ⟶ S)
    [IsOpenImmersion openImmersion]

/- Lemma 107.2.3. The predeformation category at a finite-type field-valued point
of an algebraic stack locally of finite type over a locally Noetherian scheme
is a deformation category, with finite-dimensional tangent and infinitesimal
automorphism spaces. -/

end AlgebraicGeometry.GroupoidsOver.Predeformation
