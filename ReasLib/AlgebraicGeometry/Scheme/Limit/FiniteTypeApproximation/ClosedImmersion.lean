/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Operations

/-!
# Finite-presentation approximation by closed immersions

This file records directed limit presentations of locally finite type scheme morphisms by
quasi-compact, quasi-separated schemes of finite presentation, with closed-immersion transition
maps and projections.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Limit

/-- Fixed data form a closed-immersion finite-presentation approximation when their cone is
limiting, their structure maps are compatible over the base, every stage is quasi-compact and
quasi-separated and of finite presentation over the base, and all transition maps and limit
projections are closed immersions. -/
def IsClosedImmersionFinitePresentationApproximation {I : Type u} [Preorder I]
    {X S : Scheme.{u}} (f : X ⟶ S) (D : OrderDual I ⥤ Scheme.{u})
    (π : (Functor.const (OrderDual I)).obj X ⟶ D)
    (σ : ∀ j : I, D.obj j ⟶ S) : Prop :=
  Nonempty (IsLimit (⟨X, π⟩ : Cone D)) ∧
    (∀ {j k : I} (hjk : j ≤ k), D.map (homOfLE hjk) ≫ σ j = σ k) ∧
    (∀ j : I, π.app j ≫ σ j = f) ∧
    (∀ j : I, Scheme.Hom.FinitePresentation (σ j)) ∧
    (∀ j : I, CompactSpace (D.obj j)) ∧
    (∀ j : I, QuasiSeparatedSpace (D.obj j)) ∧
    (∀ {j k : I} (hjk : j ≤ k), IsClosedImmersion (D.map (homOfLE hjk))) ∧
    ∀ j : I, IsClosedImmersion (π.app j)

namespace IsClosedImmersionFinitePresentationApproximation

end IsClosedImmersionFinitePresentationApproximation

end AlgebraicGeometry.Scheme.Limit
