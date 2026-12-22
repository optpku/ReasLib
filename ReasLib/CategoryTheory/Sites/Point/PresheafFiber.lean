/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Point.OfIsCofiltered
public import ReasLib.CategoryTheory.Sites.Point.OrderedRefinement.Basic
public import ReasLib.CategoryTheory.Sites.Point.EssentiallySmallFiber.Basic
public import ReasLib.CategoryTheory.Sites.Point.Reindexing.Fiber
public import ReasLib.CategoryTheory.Sites.Point.Reindexing.OrderEmbedding.Basic
public import ReasLib.CategoryTheory.Sites.Point.EssentiallySmallFiber.PresheafFiber

/-!
# Stagewise cocones for inverse-system presheaf fibers

This module exposes the colimit presentation of the presheaf fiber of an
essentially-small cofiltered inverse system. The directed-preorder case is a
thin specialization. The construction is independent of a Grothendieck
topology and can be used by any construction based on
`ofIsCofiltered.fiber`.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v w q w₀ w₁ v₀ v₁

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered

variable {C : Type u} [Category.{v} C]

namespace Directed

-- This bridge is implementation-local: the fiber universe is chosen to contain the index type.
attribute [local instance] initiallySmall_of_essentiallySmall

end Directed

namespace EssentiallySmallFiber

variable {I : Type w₀} [Category.{v₀} I]
variable [LocallySmall.{q} C] [EssentiallySmall.{q} Iᵒᵖ]

section CanonicalUniverse

variable {I : Type w₀} [Category.{v₀} I]
variable [LocallySmall.{max u v w₀ v₀} C]
variable [EssentiallySmall.{max u v w₀ v₀} Iᵒᵖ]

/-- The canonical generator in the universe selected by `fiberMax`.  This is the ergonomic
specialization of `mk`; downstream statements should use it instead of exposing the fiber
universe parameters of the underlying `fiber` construction. -/
noncomputable abbrev mkMax {S : Iᵒᵖ ⥤ C} {U : Iᵒᵖ} {W : C} (f : S.obj U ⟶ W) :
    (EssentiallySmallFiber.fiberMax S).obj W :=
  mk.{u, v, max u v w₀ v₀, w₀, v₀} f

/-- The canonical map from a stage section into the `presheafFiberMax` of an essentially-small
inverse system. -/
noncomputable abbrev toPresheafFiberMax
    (S : Iᵒᵖ ⥤ C) (X : C) (x : (EssentiallySmallFiber.fiberMax S).obj X)
    (F : Cᵒᵖ ⥤ Type (max u v w₀ v₀)) :
    F.obj (op X) ⟶ (EssentiallySmallFiber.presheafFiberMax S).obj F :=
  toPresheafFiber.{u, v, max u v w₀ v₀, w₀, v₀} S X x F

end CanonicalUniverse

section OfIsCofiltered

variable [IsCofiltered Iᵒᵖ]

end OfIsCofiltered

end EssentiallySmallFiber

namespace EssentiallySmallFiber

section CanonicalDirectedPresentation

variable {ι : Type w} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
variable [LocallySmall.{max u v w} C]

end CanonicalDirectedPresentation

end EssentiallySmallFiber

end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
