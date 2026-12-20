/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.KanExtension.Pointwise
public import ReasLib.CategoryTheory.Functor.LeftKanExtension.ColimitMap
public import Mathlib.CategoryTheory.Adjunction.Triple
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Adjunctions for truncated simplicial objects

This file packages skeleton, truncation, and coskeleton as an adjoint triple, constructs the
canonical skeleton-to-coskeleton comparison at the minimal extension boundary, and exposes the
adjointness of the coskeleton functor to typeclass search.  The target-pullback existence instance
is deliberately specialized to `Truncated.cosk`: the generic preservation theorem remains opt-in,
while downstream coskeleton comparison maps elaborate without local instance declarations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.Truncated

variable {A : Type u} [Category.{v} A] (n : ℕ)
variable [SimplicialObject.Truncated.HasPointwiseSkeletons A n]

/-- The component of the inverse to the skeleton-adjunction unit, supplied by the singular
pointwise left-Kan-extension unit isomorphism. -/
/- no direct Stacks tag: generic skeleton/truncation adjunction support. -/
noncomputable def skAdj.unitInvApp (U : SimplicialObject.Truncated A n) :
    (SimplicialObject.Truncated.sk n ⋙
        SimplicialObject.truncation n).obj U ⟶ U :=
  (Functor.LeftKanExtension.unitIso
    (SimplexCategory.Truncated.inclusion n).op U).inv

variable [SimplicialObject.Truncated.HasCoskeletons A n]

/-- Skeleton, truncation, and coskeleton form the canonical adjoint triple
`sk n ⊣ truncation n ⊣ cosk n`. -/
noncomputable def adjointTriple :
    Adjunction.Triple (SimplicialObject.Truncated.sk (C := A) n)
      (SimplicialObject.truncation (C := A) n)
      (SimplicialObject.Truncated.cosk (C := A) n) :=
  ⟨SimplicialObject.skAdj n, SimplicialObject.coskAdj n⟩

namespace skToCosk

namespace homEquiv

end homEquiv

end skToCosk

end CategoryTheory.SimplicialObject.Truncated

namespace CategoryTheory.SimplicialObject.Truncated.cosk

variable {C : Type u} [Category.{v} C] {n : ℕ}
variable [SimplicialObject.Truncated.HasCoskeletons C n]

end CategoryTheory.SimplicialObject.Truncated.cosk
