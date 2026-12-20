/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.IndexedSite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Continuous functors between indexed sites

`PreZeroHypercover.IsContinuous` defines continuity for a functor between sites
specified by indexed covering families. Applying the functor to the arrows of
any chosen cover gives a chosen cover of the image of its target, with the same
index type. For each arrow in a chosen cover and each base-change map into its
target, the functor preserves the pullback of that pair of arrows.
-/

@[expose] public section

universe w uC uD vC vD

namespace CategoryTheory.PreZeroHypercover

open Category Limits

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

/-- A functor between selected indexed-family sites is continuous if it sends every selected
covering family to a selected covering family and preserves pullbacks along its members. -/
class IsContinuous (u : C ⥤ D)
    (J : ∀ target : C, Set (PreZeroHypercover.{w} target))
    (K : ∀ target : D, Set (PreZeroHypercover.{w} target))
    [IsSite J] [IsSite K] : Prop where
  /-- The indexed image of every selected covering family is selected. -/
  map_mem : ∀ {target : C} (family : PreZeroHypercover.{w} target),
    family ∈ J target → family.map u ∈ K (u.obj target)
  /-- Pullbacks along each member of a selected covering family are preserved. -/
  preservesPullback : ∀ {target : C} (family : PreZeroHypercover.{w} target),
    family ∈ J target → ∀ (index : family.I₀) {T : C} (base : T ⟶ target),
      PreservesLimit (cospan base (family.f index)) u

namespace IsContinuous

variable {u : C ⥤ D}
variable {J : ∀ target : C, Set (PreZeroHypercover.{w} target)}
variable {K : ∀ target : D, Set (PreZeroHypercover.{w} target)}
variable [IsSite J] [IsSite K]

end IsContinuous

end CategoryTheory.PreZeroHypercover
