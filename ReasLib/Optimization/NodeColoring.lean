/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Set.Defs

/-!
# A binary formulation of vertex coloring

Binary assignment variables give each vertex one color and forbid adjacent
vertices from sharing a color. Linking constraints require the
corresponding color-usage variable to be one for any assigned color. The
objective sums the color-usage variables. Every proper coloring yields a
feasible assignment by taking the indicators of its vertex colors and its
used colors.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*, Section 2.14.
-/

open scoped BigOperators

@[expose] public section

namespace SimpleGraph
namespace NodeColoring

universe u v

variable {V : Type u} {C : Type v} [Fintype V] [Fintype C]

/-- The node-color formulation objective is the sum of the color-usage variables. -/
def objective (y : C → ℤ) : ℤ := ∑ c, y c

/-- Unfolding equation for the node-color formulation objective. -/
theorem objective_def (y : C → ℤ) : objective y = ∑ c, y c := by
  rfl

/-- A node-color formulation solution satisfies adjacency, linking, assignment, and binary
constraints for its vertex-color and color-usage variables. -/
def feasible (G : SimpleGraph V) (x : V → C → ℤ) (y : C → ℤ) : Prop :=
  (∀ u v : V, G.Adj u v → ∀ c : C, x u c + x v c ≤ 1) ∧
    (∀ vtx : V, ∀ c : C, x vtx c ≤ y c) ∧
    (∀ vtx : V, ∑ c, x vtx c = 1) ∧
    (∀ vtx : V, ∀ c : C, x vtx c = 0 ∨ x vtx c = 1) ∧
      ∀ c : C, y c = 0 ∨ y c = 1

/-- Membership in `feasible G x y` is the conjunction of the formulation constraints. -/
theorem feasible_iff {G : SimpleGraph V} {x : V → C → ℤ} {y : C → ℤ} :
    feasible G x y ↔
      (∀ u v : V, G.Adj u v → ∀ c : C, x u c + x v c ≤ 1) ∧
        (∀ vtx : V, ∀ c : C, x vtx c ≤ y c) ∧
        (∀ vtx : V, ∑ c, x vtx c = 1) ∧
        (∀ vtx : V, ∀ c : C, x vtx c = 0 ∨ x vtx c = 1) ∧
          ∀ c : C, y c = 0 ∨ y c = 1 := by
  rfl

/-- The integer objective values attained by feasible node-color formulations on `G`. -/
def objectiveValues (G : SimpleGraph V) : Set ℤ :=
  {r | ∃ x : V → C → ℤ, ∃ y : C → ℤ, feasible G x y ∧ objective y = r}

/-- Membership in `objectiveValues G` means that feasible variables attain the value `r`. -/
theorem mem_objectiveValues_iff {G : SimpleGraph V} {r : ℤ} :
    r ∈ objectiveValues (C := C) G ↔
      ∃ x : V → C → ℤ, ∃ y : C → ℤ, feasible G x y ∧ objective y = r := by
  rfl

/-- Under a color-cardinality bound, attained objective values have the same witness
characterization as the unrestricted formulation. -/
theorem mem_objectiveValues_iff_of_card_ge_chromaticNumber
    {G : SimpleGraph V} {r : ℤ}
    (h_card_ge_chromaticNumber : Fintype.card C ≥ ENat.toNat G.chromaticNumber) :
    r ∈ objectiveValues (C := C) G ↔
      ∃ x : V → C → ℤ, ∃ y : C → ℤ, feasible G x y ∧ objective y = r := by
  exact mem_objectiveValues_iff

/-- Integer indicators recording whether vertex `v` receives color `c` under a graph coloring. -/
noncomputable def vertexColorIndicator {G : SimpleGraph V} (κ : G.Coloring C) :
    V → C → ℤ :=
  fun vtx c ↦ @ite ℤ (κ vtx = c) (Classical.propDecidable _) 1 0

/-- Integer indicators recording whether color `c` is used by a graph coloring. -/
noncomputable def usedColorIndicator {G : SimpleGraph V} (κ : G.Coloring C) : C → ℤ :=
  fun c ↦ @ite ℤ (∃ vtx : V, κ vtx = c) (Classical.propDecidable _) 1 0

/-- Indicators extracted from a proper graph coloring satisfy the node-color formulation
constraints. -/
theorem feasible_ofColoring {G : SimpleGraph V} (κ : G.Coloring C) :
    feasible G (vertexColorIndicator κ) (usedColorIndicator κ) := by
  classical
  rw [feasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv c
    by_cases huc : κ u = c
    · have hvc : κ v ≠ c := by
        intro hvc
        exact κ.valid huv (huc.trans hvc.symm)
      simp [vertexColorIndicator, huc, hvc]
    · by_cases hvc : κ v = c <;> simp [vertexColorIndicator, huc, hvc]
  · intro vtx c
    by_cases hvc : κ vtx = c
    · have hused : ∃ w : V, κ w = c := ⟨vtx, hvc⟩
      simp [vertexColorIndicator, usedColorIndicator, hvc, hused]
    · by_cases hused : ∃ w : V, κ w = c <;>
        simp [vertexColorIndicator, usedColorIndicator, hvc, hused]
  · intro vtx
    rw [Finset.sum_eq_single (κ vtx)]
    · simp [vertexColorIndicator]
    · intro c _ hc
      simp [vertexColorIndicator, hc.symm]
    · simp
  · intro vtx c
    by_cases hvc : κ vtx = c
    · right; simp [vertexColorIndicator, hvc]
    · left; simp [vertexColorIndicator, hvc]
  · intro c
    by_cases hused : ∃ vtx : V, κ vtx = c
    · right; simp [usedColorIndicator, hused]
    · left; simp [usedColorIndicator, hused]

end NodeColoring
end SimpleGraph
