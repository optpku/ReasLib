/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.IsLimit
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation

/-!
# Relative finite-presentation approximation of algebraic spaces

For a morphism X to Y of algebraic spaces over a scheme, this module defines
what it means for a diagram indexed by the opposite of a preorder to
approximate the morphism over Y. The source X is the limit of the diagram.
The transition morphisms are affine, and each stage maps to Y by a morphism
of finite presentation. Composing any limit projection with its stage map
recovers the original morphism.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A diagram approximates a morphism when its cone with vertex the source is
limiting, its legs recover the morphism over the target, its transition maps
are affine, and its stage maps have finite presentation. -/
def IsRelativeFinitePresentationApproximation {S : Scheme.{u}} {I : Type u} [Preorder I]
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) (D : OrderDual I ⥤ AlgebraicSpace S)
    (π : (Functor.const (OrderDual I)).obj X ⟶ D)
    (σ : D ⟶ (Functor.const (OrderDual I)).obj Y) : Prop :=
  Nonempty (IsLimit (Cone.mk X π)) ∧
    (∀ i, π.app i ≫ σ.app i = f) ∧
    (∀ {i j : I} (h : i ≤ j), Affine (D.map (homOfLE h))) ∧
    ∀ i, FinitePresentation (σ.app i)

/-- A relative finite-presentation approximation is precisely a limiting cone
recovering the morphism over the target, with affine transitions and
finite-presentation stage maps. -/
theorem isRelativeFinitePresentationApproximation_iff
    {S : Scheme.{u}} {I : Type u} [Preorder I] {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (D : OrderDual I ⥤ AlgebraicSpace S)
    (π : (Functor.const (OrderDual I)).obj X ⟶ D)
    (σ : D ⟶ (Functor.const (OrderDual I)).obj Y) :
    IsRelativeFinitePresentationApproximation f D π σ ↔
      Nonempty (IsLimit (Cone.mk X π)) ∧
        (∀ i, π.app i ≫ σ.app i = f) ∧
        (∀ {i j : I} (h : i ≤ j), Affine (D.map (homOfLE h))) ∧
        ∀ i, FinitePresentation (σ.app i) :=
  Iff.rfl

end AlgebraicGeometry.AlgebraicSpace
