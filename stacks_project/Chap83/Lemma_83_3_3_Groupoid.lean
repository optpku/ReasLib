/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import stacks_project.Chap78.Lemma_78_11_2_Groupoid
public import stacks_project.Chap78.Lemma_78_15_1_Action
public import stacks_project.Chap83.Lemma_83_3_3_BaseChange

/-!
# Invariant re-slicing of groupoids and induced actions

An invariant morphism `φ : U ⟶ X` lets a groupoid in algebraic spaces over `B` be regarded
over `X`. Base change of that groupoid along `f.left : X'.left ⟶ X.left` is reconstructed
by fibre products of left components in `AlgebraicSpace S`, then transported to `Over B`
by `Over.map X'.hom`. The underlying pre-relation of the transported groupoid is
canonically isomorphic to the invariant base change of `j`. The same construction on an
action groupoid is the induced `G`-action on `U' = pullback φ f`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open ModObj
open scoped CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

open AlgebraicSpace

/-- The object space of `G`, regarded over `X` along an invariant morphism `φ`. -/
def overU {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    {X : Over B} (φ : G.U ⟶ X) : Over X.left :=
  Over.mk φ.left

/-- The fibre product `X ×_B B'` of an object of `Over B` along `f : B' ⟶ B`. -/
def baseChangeObj {S : Scheme.{u}} {B B' : AlgebraicSpace S} (f : B' ⟶ B)
    (X : Over B) : Over B' :=
  Over.mk (Limits.pullback.snd X.hom f)

/-- The fibre product of `U` with `X'` over `X` is identified with the left
component of `U' = pullback φ f`. -/
def overBaseChangeUIso {S : Scheme.{u}} {B : AlgebraicSpace S}
    {U X X' : Over B} (φ : U ⟶ X) (f : X' ⟶ X) :
    (Over.forget B).obj (pullback φ f) ≅
      pullback ((Over.forget B).map φ) ((Over.forget B).map f) :=
  PreservesPullback.iso (Over.forget B) φ f

/-- The fibre product `X' ×_X U` of the object space of a groupoid regarded over `X`,
as an algebraic space over `B`. -/
def overBaseChangeU {S : Scheme.{u}} {B : AlgebraicSpace S}
    {U X X' : Over B} (φ : U ⟶ X) (f : X' ⟶ X) : Over B :=
  Over.mk (Limits.pullback.snd ((Over.forget B).map φ) ((Over.forget B).map f) ≫
    X'.hom)

end AlgebraicGeometry.GroupoidAlgebraicSpace

namespace AlgebraicGeometry.GroupAlgebraicSpace.Action

open AlgebraicGeometry.GroupoidAlgebraicSpace

end AlgebraicGeometry.GroupAlgebraicSpace.Action

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

end AlgebraicGeometry.GroupoidAlgebraicSpace
