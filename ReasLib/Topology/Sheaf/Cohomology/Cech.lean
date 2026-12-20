/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import ReasLib.Topology.Opens.Instances
public import ReasLib.Topology.Presheaf.Cech.Basic
public import ReasLib.Topology.Presheaf.Cech.Coordinates
public import ReasLib.Topology.Sheaf.Cohomology.Cech.ColimitComparison
public import ReasLib.Topology.Sheaf.Cohomology.Cech.LowDegree
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Čech vanishing from surjective restriction maps

This leaf owns the reusable topological Čech statement used by the flasque-sheaf arguments in
Chapter 20.  Finite intersections and their arbitrary unions are expressed in the presheaf Cech
namespace; the vanishing theorem is then exposed at the sheaf cohomology layer.  No chapter file
is imported here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped BigOperators

noncomputable section

universe u v

namespace TopCat.Presheaf.Cech

variable {X : TopCat.{u}} {ι : Type v}

/-- An open is a union of finite Cech intersections of an indexed family.

The indexing subtype is canonical: choosing a set of finite tuples avoids forcing an auxiliary
index type or exposing a witness family as part of downstream statements.
-/
@[stacks 0A36 "unions of finite Cech intersections"]
def IsUnionOfFiniteIntersections (𝒰 : ι → Opens X) (U' : Opens X) : Prop :=
  ∃ s : Set (Σ n : ℕ, Fin (n + 1) → ι),
    U' = iSup fun σ : s ↦ intersection 𝒰 σ.1.2

end TopCat.Presheaf.Cech

namespace TopCat.Sheaf.Cohomology.Cech

variable {X : TopCat.{u}} {ι : Type v}

end TopCat.Sheaf.Cohomology.Cech

end
