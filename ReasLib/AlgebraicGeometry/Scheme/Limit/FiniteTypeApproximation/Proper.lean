/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.FiniteTypeApproximation
public import ReasLib.AlgebraicGeometry.Scheme.Limit.FiniteTypeApproximation.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Limit.MorphismBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Finite-presentation approximation of proper morphisms

This file records directed limit presentations of proper scheme morphisms by proper,
finite-presentation stages with closed-immersion transition maps and projections.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Limit.FiniteTypeApproximation

/-- Fixed data form a proper closed-immersion finite-presentation approximation when their cone
is limiting, their structure maps are compatible over the base and recover the original
morphism, every stage map is proper and of finite presentation, and every transition map and
limit projection is a closed immersion. -/
def IsProperClosedImmersion {I : Type u} [Preorder I]
    {X S : Scheme.{u}} (f : X ⟶ S) (D : OrderDual I ⥤ Scheme.{u})
    (π : (Functor.const (OrderDual I)).obj X ⟶ D)
    (σ : ∀ j : I, D.obj j ⟶ S) : Prop :=
  Nonempty (IsLimit (⟨X, π⟩ : Cone D)) ∧
    (∀ {j k : I} (hjk : j ≤ k), D.map (homOfLE hjk) ≫ σ j = σ k) ∧
    (∀ j : I, π.app j ≫ σ j = f) ∧
    (∀ j : I, IsProper (σ j)) ∧
    (∀ j : I, Scheme.Hom.FinitePresentation (σ j)) ∧
    (∀ {j k : I} (hjk : j ≤ k), IsClosedImmersion (D.map (homOfLE hjk))) ∧
    ∀ j : I, IsClosedImmersion (π.app j)

end AlgebraicGeometry.Scheme.Limit.FiniteTypeApproximation

namespace AlgebraicGeometry.FinitePresentationApproximationLimitSystem

end AlgebraicGeometry.FinitePresentationApproximationLimitSystem
