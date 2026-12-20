/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import ReasLib.AlgebraicTopology.Sphere.SimplyConnected
public import ReasLib.Topology.Covering.Universal
public import ReasLib.Topology.ProjectiveSpace.Antipodal

/-!
# The universal cover of real projective space

In dimension at least two, the sphere is simply connected, so its antipodal quotient
map is a universal cover of real projective space. The fundamental group at each
basepoint has cardinality two because the covering fiber has two points. It is
therefore isomorphic to the cyclic group of order two.
-/

public section

open scoped TopCat

namespace RealProjectiveSpace

/-- For `2 ≤ n`, the antipodal quotient map from `𝕊 n` to `RealProjectiveSpace n` is
a universal covering map. It is surjective with path-connected evenly covered neighborhoods, and
the sphere is simply connected. -/
theorem isUniversalCoveringMap_quotient {n : ℕ} (hn : 2 ≤ n) :
    IsUniversalCoveringMap (sphereToRealProjectiveSpace n) := by
  refine ⟨?_, TopCat.sphere.simplyConnectedSpace_of_two_le hn⟩
  have hsurj : Function.Surjective (sphereToRealProjectiveSpace n) := by
    change Function.Surjective (Quotient.mk'' : 𝕊 n → RealProjectiveSpace n)
    exact Quotient.mk''_surjective
  exact (sphereToRealProjectiveSpace_isCoveringMap n).isPathConnectedCoveringMap hsurj

/-- For `2 ≤ n`, the fundamental group based at the projective class of a sphere point
has cardinality two. -/
private theorem fundamentalGroup_card_two_at_quotient {n : ℕ} (hn : 2 ≤ n) (y : 𝕊 n) :
    Nat.card (FundamentalGroup (RealProjectiveSpace n) (sphereToRealProjectiveSpace n y)) = 2 := by
  calc
    _ = Nat.card (sphereToRealProjectiveSpace n ⁻¹' {sphereToRealProjectiveSpace n y}) :=
      Nat.card_congr ((isUniversalCoveringMap_quotient hn).fundamentalGroupFiberEquiv y)
    _ = Nat.card Bool := Nat.card_congr (fiberEquivBool n y)
    _ = 2 := by simp

/-- For `2 ≤ n`, the fundamental group of real projective space at any basepoint is
multiplicatively equivalent to the cyclic group of order two. -/
theorem fundamentalGroupMulEquivZModTwo {n : ℕ} (hn : 2 ≤ n) (x : RealProjectiveSpace n) :
    Nonempty (FundamentalGroup (RealProjectiveSpace n) x ≃* Multiplicative (ZMod 2)) := by
  rcases Quotient.exists_rep x with ⟨y, rfl⟩
  exact ⟨mulEquivOfPrimeCardEq (fundamentalGroup_card_two_at_quotient hn y) (by simp)⟩

end RealProjectiveSpace
