/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.Algebra.Category.CommRingCat.InverseSystem
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Support.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FlatOver.BaseChange

/-!
# Proper flat formal systems of modules on algebraic spaces

A sequential inverse system of rings with a chosen limit supports cartesian closed
algebraic-space stages and compatible finitely presented flat modules with proper support.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

/-- `Spec(A_n)` as an algebraic space over `Spec A`, where `A` is the vertex of the chosen
limit cone. -/
abbrev stageSpec {A : SequentialInverseSystem CommRingCat.{u}} (A_lim : LimitCone A) (n : ℕ) :
    AlgebraicSpace (Spec A_lim.cone.pt) :=
  ofOver (Over.mk (Spec.map (A_lim.cone.stageMap n)))

/-- The canonical morphism `Spec(A_n) ⟶ Spec A` in `AlgebraicSpace (Spec A)`. -/
def stageSpecToBase {A : SequentialInverseSystem CommRingCat.{u}} (A_lim : LimitCone A) (n : ℕ) :
    stageSpec A_lim n ⟶ ofOver (Over.mk (𝟙 (Spec A_lim.cone.pt))) :=
  ofOverHomMk (Spec.map (A_lim.cone.stageMap n)) (Category.comp_id _)

namespace ProperFlatFormalSystem

end ProperFlatFormalSystem

end AlgebraicGeometry.AlgebraicSpace.Modules

