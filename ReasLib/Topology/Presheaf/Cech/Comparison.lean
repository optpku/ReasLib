/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Topology.Presheaf.Cech.Basic
public import ReasLib.CategoryTheory.Sites.Torsor.IsoClasses
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Image comparisons for Cech cohomology

This leaf separates the reusable shape of a comparison map from any particular cohomology
construction.  A comparison is an injective map whose range is the image of a distinguished class
map on a specified subset.  The cover-specialized view uses the canonical subset of torsor
isomorphism classes which are trivial on a family.  No chapter file, H¹ construction, or chosen
inverse is imported here.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open CategoryTheory.Sheaf

noncomputable section

universe uα uβ uγ w v u uι

namespace TopCat.Presheaf.Cech.Comparison

variable {α : Type uα} {β : Type uβ} {γ : Type uγ}

/-- A map is a comparison when it is injective and its range is the image of `κ` on `S`. -/
@[stacks 0B8R "generic injective-image comparison predicate"]
def IsComparison (τ : α → β) (κ : γ → β) (S : Set γ) : Prop :=
  Function.Injective τ ∧ Set.range τ = κ '' S

section Torsor

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable {G : CategoryTheory.Sheaf J GrpCat.{w}} {ι : Type uι}

end Torsor

end TopCat.Presheaf.Cech.Comparison

end
