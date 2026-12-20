/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.MeasurableSpace.PrefixCylinders
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.Compactness.Compact

/-!
# Topology of prefix cylinders

A prefix cylinder in a sequence space fixes a finite initial word. Over a discrete
alphabet these cylinders are open and closed in the product topology. For a finite
alphabet they are also compact, so a countable cover of one prefix cylinder by
prefix cylinders admits a finite subcover.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 1.
-/

public section

universe u

open Set

namespace MeasureTheory

variable {E : Type u}

/-- The cylinder fixing a word of length `n + 1` is the `PiNat.cylinder` centered at
the extension of that word by its first letter. -/
lemma prefix_eq_piNatCylinder {n : ℕ} (x : Fin (n + 1) → E) :
    {ω | ∀ i : Fin (n + 1), ω i = x i} =
      PiNat.cylinder (fun k ↦ if hk : k < n + 1 then x ⟨k, hk⟩ else x 0) (n + 1) := by
  ext ω
  rw [PiNat.mem_cylinder_iff]
  constructor
  · intro h i hi
    simpa [hi] using h ⟨i, hi⟩
  · intro h i
    simpa [i.is_lt] using h i i.is_lt

/-- Every member of `prefixCylinderFamily E` is open in the product topology on `ℕ → E`
when the alphabet `E` has the discrete topology. -/
lemma isOpen_of_mem_prefixCylinderFamily [TopologicalSpace E] [DiscreteTopology E]
    {s : Set (ℕ → E)} (hs : s ∈ prefixCylinderFamily E) : IsOpen s := by
  have hs' : s = ∅ ∨ ∃ n : ℕ, ∃ x : Fin (n + 1) → E, s = {ω | ∀ i : Fin (n + 1), ω i = x i} := hs
  rcases hs' with rfl | ⟨n, x, rfl⟩
  · exact isOpen_empty
  · rw [prefix_eq_piNatCylinder x]
    exact PiNat.isOpen_cylinder (E := fun _ : ℕ ↦ E)
      (fun k ↦ if hk : k < n + 1 then x ⟨k, hk⟩ else x 0) (n + 1)

/-- Every member of `prefixCylinderFamily E` is closed in the product topology on `ℕ → E`
when the alphabet `E` has the discrete topology. -/
lemma isClosed_of_mem_prefixCylinderFamily [TopologicalSpace E] [DiscreteTopology E]
    {s : Set (ℕ → E)} (hs : s ∈ prefixCylinderFamily E) : IsClosed s := by
  have hs' : s = ∅ ∨ ∃ n : ℕ, ∃ x : Fin (n + 1) → E, s = {ω | ∀ i : Fin (n + 1), ω i = x i} := hs
  rcases hs' with rfl | ⟨n, x, rfl⟩
  · exact isClosed_empty
  · rw [prefix_eq_piNatCylinder x, PiNat.cylinder_eq_pi]
    apply isClosed_set_pi
    exact fun _ _ ↦ isClosed_discrete _

/-- Every member of `prefixCylinderFamily E` is compact in the product topology on `ℕ → E`
when the alphabet `E` is finite and discrete. -/
lemma isCompact_of_mem_prefixCylinderFamily [Finite E] [TopologicalSpace E] [DiscreteTopology E]
    {s : Set (ℕ → E)} (hs : s ∈ prefixCylinderFamily E) : IsCompact s := by
  -- Closed subsets of the compact ambient product are compact.
  exact (isClosed_of_mem_prefixCylinderFamily hs).isCompact

/-- If a sequence of prefix cylinders over a finite alphabet covers a prefix cylinder,
then finitely many of its indexed members already cover that cylinder. -/
theorem prefixCylinder_finite_subcover [Finite E]
    {A : Set (ℕ → E)} (hA : A ∈ prefixCylinderFamily E) (cover : ℕ → Set (ℕ → E))
    (hcover_mem : ∀ n, cover n ∈ prefixCylinderFamily E) (hcover : A ⊆ ⋃ n, cover n) :
    ∃ s : Finset ℕ, A ⊆ ⋃ n ∈ s, cover n := by
  -- In the product of discrete topologies, the covered cylinder is compact and the cover is open.
  exact @IsCompact.elim_finite_subcover (ℕ → E) (@Pi.topologicalSpace ℕ (fun _ ↦ E) fun _ ↦ ⊥)
    A ℕ (@isCompact_of_mem_prefixCylinderFamily E ‹Finite E› ⊥ (discreteTopology_bot E) A hA)
    cover (fun n ↦ @isOpen_of_mem_prefixCylinderFamily E ⊥ (discreteTopology_bot E) (cover n)
      (hcover_mem n)) hcover

end MeasureTheory
