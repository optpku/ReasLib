/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine

/-!
# Stagewise sheaf atlases of a directed affine system

The stagewise atlas and its kernel-pair diagram are formed in the category of fppf sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DirectedAffine

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]

/-- The cofinal tail `{ i | i0 ≤ i }` of a directed preorder. -/
abbrev Tail (i0 : I) : Type u := { i : I // i0 ≤ i }

variable {S : Scheme.{u}} (D : OrderDual I ⥤ AlgebraicSpace S)
variable (i0 : I) (P : Presentation (D.obj (OrderDual.toDual i0)))

/-- The tail contains the base index. -/
instance instNonempty_tail : Nonempty (Tail i0) :=
  ⟨⟨i0, le_rfl⟩⟩

/-- The tail inherits directedness from the ambient preorder. -/
instance instIsDirected_tail : IsDirected (Tail i0) (· ≤ ·) where
  directed a b :=
    ⟨⟨Classical.choose (directed_of (· ≤ ·) a.1 b.1),
        le_trans a.2 (Classical.choose_spec (directed_of (· ≤ ·) a.1 b.1)).1⟩,
      (Classical.choose_spec (directed_of (· ≤ ·) a.1 b.1)).1,
      (Classical.choose_spec (directed_of (· ≤ ·) a.1 b.1)).2⟩

namespace Atlas

end Atlas

end AlgebraicGeometry.AlgebraicSpace.DirectedAffine
