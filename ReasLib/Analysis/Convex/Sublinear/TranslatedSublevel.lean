/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Sublinear
import Mathlib.Topology.Algebra.Affine

/-!
# Translated unit sublevels of sublinear functions

The shifted unit sublevel at `f` consists of all points `x` for which
`ψ (x - f) ≤ 1`. It is convex when `ψ` is sublinear. In a finite-dimensional
real normed space, the interior consists exactly of the points where the
translated inequality is strict.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 6.5.
-/

public section

open Filter

namespace Function

/-- The unit sublevel set of `ψ` shifted by `f` consists of the points `x` with
`ψ (x - f) ≤ 1`. -/
@[expose] def shiftedUnitSublevelSet {E : Type*} [Sub E] (f : E) (ψ : E → ℝ) : Set E :=
  {x | ψ (x - f) ≤ 1}

/-- Membership in the shifted unit sublevel set is the weak inequality at the translated point. -/
theorem mem_shiftedUnitSublevelSet_iff {E : Type*} [Sub E] {f x : E} {ψ : E → ℝ} :
    x ∈ shiftedUnitSublevelSet f ψ ↔ ψ (x - f) ≤ 1 :=
  Iff.rfl

namespace Sublinear

/-- The shifted unit sublevel set of a sublinear map on a real module is convex. -/
theorem convex_shiftedUnitSublevelSet {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E} {ψ : E → ℝ} (hψ : Sublinear ψ) : Convex ℝ (shiftedUnitSublevelSet f ψ) := by
  have hconv : Convex ℝ {x | ψ x ≤ 1} := by
    simpa using hψ.convexOn_univ.convex_le 1
  simpa [shiftedUnitSublevelSet, Set.preimage, sub_eq_add_neg, add_comm]
    using hconv.translate_preimage_right (-f)

/-- For a sublinear map on a finite-dimensional real normed space, the interior of its shifted
unit sublevel set consists of the points where the translated value is strictly below one. -/
theorem mem_interior_shiftedUnitSublevelSet_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E} {ψ : E → ℝ} (hψ : Sublinear ψ) {x : E} :
    x ∈ interior (shiftedUnitSublevelSet f ψ) ↔ ψ (x - f) < 1 := by
  constructor
  · intro hx
    let K : Set E := {y | ψ y ≤ 1}
    -- Translation identifies the shifted interior with the interior at the origin.
    have htranslate : x ∈ interior (shiftedUnitSublevelSet f ψ) ↔ x - f ∈ interior K := by
      change x ∈ interior ((Homeomorph.subRight f) ⁻¹' K) ↔ x - f ∈ interior K
      rw [← (Homeomorph.subRight f).preimage_interior K]
      rfl
    have hxK := htranslate.mp hx
    have hxmem : x - f ∈ K := interior_subset hxK
    have hxle : ψ (x - f) ≤ 1 := hxmem
    -- A slight dilation of an interior point stays in the sublevel set.
    -- Positive homogeneity then rules out a value equal to one.
    by_contra hnotlt
    have hxeq : ψ (x - f) = 1 := le_antisymm hxle (le_of_not_gt hnotlt)
    have hhom :
        ∀ᶠ δ in nhdsWithin (1 : ℝ) (Set.Ioi (1 : ℝ)),
          AffineMap.homothety (0 : E) δ (x - f) ∈ K :=
      (eventually_homothety_mem_of_mem_interior ℝ (0 : E) hxK).filter_mono
        nhdsWithin_le_nhds
    rcases (hhom.and self_mem_nhdsWithin).exists with ⟨δ, hδK, hδgt⟩
    have hδgt' : 1 < δ := hδgt
    have hδpos : 0 < δ := zero_lt_one.trans hδgt'
    have hδle : ψ (δ • (x - f)) ≤ 1 := by
      have hδK' : ψ (AffineMap.homothety (0 : E) δ (x - f)) ≤ 1 := hδK
      simpa [AffineMap.homothety_apply] using hδK'
    rw [hψ.positivelyHomogeneous _ _ hδpos, hxeq, mul_one] at hδle
    exact (not_lt_of_ge hδle) hδgt'
  · intro hx
    -- The strict sublevel of the continuous translated map lies in the weak sublevel interior.
    have hcont : Continuous fun y : E ↦ ψ (y - f) :=
      hψ.continuous.comp (continuous_id.sub continuous_const)
    exact (lt_subset_interior_le hcont continuous_const) hx

end Sublinear
end Function
