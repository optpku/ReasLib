/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Comma.Over.Map
public import ReasLib.CategoryTheory.Sites.Over.Continuity
public import ReasLib.CategoryTheory.Sites.Over.Cocontinuity
public import ReasLib.CategoryTheory.Sites.Over.IdentityCover
public import ReasLib.CategoryTheory.Sites.Over.MorphismOfSites
public import ReasLib.CategoryTheory.Sites.Over.Pushforward
public import ReasLib.CategoryTheory.Sites.Over.SheafCompose
public import ReasLib.CategoryTheory.Sites.Over.Topos
public import ReasLib.CategoryTheory.Sites.Over.Square
public import ReasLib.CategoryTheory.Sites.Over.Adjunction
public import ReasLib.CategoryTheory.Sites.Over.Abelian
public import ReasLib.CategoryTheory.Sites.Over.Derived
public import ReasLib.CategoryTheory.Sites.Over.Derived.Unbounded
public import ReasLib.CategoryTheory.Sites.Over.Derived.Square
public import ReasLib.CategoryTheory.Sites.Over.Derived.BaseChange
public import ReasLib.CategoryTheory.Sites.FullyFaithful

/-!
# Slice-site infrastructure

This aggregate reexports the neutral elementary `Over.map` comparisons, the correspondence
between base covers and covers of the identity slice object, and normalization
lemmas for `Over.post`, including continuity, flatness, morphisms of sites,
direct-image comparisons, and coefficientwise sheaf composition under passage
to a slice.
-/

@[expose] public section

universe uC vC uD vD w

namespace CategoryTheory

namespace Over

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]

namespace ForgetFullyFaithful

/-- The unique lift of an underlying arrow to a morphism in `Over U` when every arrow into
`U` is unique. -/
noncomputable def preimage (U : C) (hU : ∀ X : C, Subsingleton (X ⟶ U))
    {X Y : Over U} (f : (Over.forget U).obj X ⟶ (Over.forget U).obj Y) : X ⟶ Y :=
  Over.homMk f (Subsingleton.elim _ _)

end ForgetFullyFaithful

end Over

end CategoryTheory
