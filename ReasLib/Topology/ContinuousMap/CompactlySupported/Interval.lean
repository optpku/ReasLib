/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Order.RealHalfLine
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Compactly supported continuous maps on the half-line

The supremum metric on compactly supported continuous maps is induced by their
inclusion into bounded continuous maps. On the nonnegative real half-line,
restriction to `[0, n]` and extension by zero are inverse operations between
maps vanishing on `[n, ∞)` and interval maps vanishing at the right endpoint.
Extension by zero preserves the supremum distance.

Each of these tail-vanishing subspaces is separable. Every compactly supported
map vanishes on such a tail for some natural number `n`, so the full space
of real-valued maps is separable in the supremum metric.
-/

public section

open scoped BoundedContinuousFunction CompactlySupported
open Set Metric Real Real.HalfLine

namespace CompactlySupportedContinuousMap

noncomputable section

/-- A compactly supported continuous map is determined by its image as a bounded continuous map. -/
lemma toBoundedContinuousFunction_injective {X E : Type*} [TopologicalSpace X]
    [PseudoMetricSpace E] [Zero E] :
    Function.Injective (toBoundedContinuousFunction : C_c(X, E) → X →ᵇ E) := by
  intro f g hfg
  ext x
  exact DFunLike.congr_fun hfg x

/-- The supremum metric on compactly supported continuous maps, pulled back along the canonical
inclusion into bounded continuous maps. -/
@[expose, implicit_reducible]
def supMetricSpace (X E : Type*) [TopologicalSpace X] [MetricSpace E] [Zero E] :
    MetricSpace (C_c(X, E)) :=
  MetricSpace.induced toBoundedContinuousFunction toBoundedContinuousFunction_injective
    inferInstance

/-- The `n`-tail-zero subspace of `C_c([0, ∞), ℝ)`. -/
@[expose] def zeroTail (n : ℕ) : Set (C_c(HalfLine, ℝ)) :=
  {f | ∀ x, natCast n ≤ x → f x = 0}

/-- The endpoint-zero subspace of `C([0, n], ℝ)`. -/
@[expose] def zeroAtRight (n : ℕ) : Set (C(natInterval n, ℝ)) :=
  {g | g (natIntervalRight n) = 0}

/-- Every compactly supported continuous map on the nonnegative real half-line vanishes on a
closed tail starting at some natural number. -/
lemma exists_zero_tail (f : C_c(HalfLine, ℝ)) :
    ∃ n : ℕ, ∀ x, natCast n ≤ x → f x = 0 := by
  let K : Set HalfLine := tsupport f
  have hK : IsCompact K := f.hasCompactSupport.isCompact
  have hBounded : BddAbove (Subtype.val '' K) := (hK.image continuous_subtype_val).bddAbove
  rcases bddAbove_def.mp hBounded with ⟨b, hb⟩
  refine ⟨Nat.ceil b + 1, ?_⟩
  intro x hx
  by_cases hxSupport : x ∈ tsupport f
  · -- A support point would lie below the compact-support bound, contradicting `x ≥ natCast n`.
    have hxLe : (x : ℝ) ≤ b := hb _ ⟨x, hxSupport, rfl⟩
    have hbLt : b < ((Nat.ceil b + 1 : ℕ) : ℝ) := by
      refine lt_of_le_of_lt (Nat.le_ceil b) ?_
      exact_mod_cast Nat.lt_succ_self (Nat.ceil b)
    have hxLt : (x : ℝ) < ((Nat.ceil b + 1 : ℕ) : ℝ) := lt_of_le_of_lt hxLe hbLt
    exact False.elim <| (not_lt_of_ge (show (((Nat.ceil b + 1 : ℕ) : ℝ) ≤ x) from hx)) hxLt
  · -- Outside the topological support the function is forced to be zero.
    simpa using image_eq_zero_of_notMem_tsupport hxSupport

/-- Tail-zero functions restrict to interval maps vanishing at the top
endpoint. -/
private lemma restrict_mem_zeroAtRight {n : ℕ} {f : C_c(HalfLine, ℝ)}
    (hf : f ∈ zeroTail n) :
    ContinuousMap.restrict (natInterval n) (f : C(HalfLine, ℝ)) ∈ zeroAtRight n :=
  hf (natCast n) le_rfl

/-- The interval extension of an endpoint-zero map to `HalfLine`. -/
private def extendZeroContinuousMap (n : ℕ) (g : zeroAtRight n) : C(HalfLine, ℝ) :=
  ContinuousMap.IccExtend (a := Real.HalfLine.zero) (b := natCast n)
    (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n) g.1

/-- The interval extension is supported inside `natInterval n`. -/
private lemma support_extendZeroContinuousMap_subset (n : ℕ) (g : zeroAtRight n) :
    Function.support (extendZeroContinuousMap n g) ⊆ natInterval n := by
  intro x hx
  refine ⟨?_, ?_⟩
  · change (0 : ℝ) ≤ (x : ℝ)
    exact x.2
  by_contra hxNotLe
  have hxGe : natCast n ≤ x := le_of_not_ge hxNotLe
  have hxZero : extendZeroContinuousMap n g x = 0 := by
    calc
      extendZeroContinuousMap n g x = g.1 (natIntervalRight n) := by
        simpa [extendZeroContinuousMap, natIntervalRight] using
          (Set.IccExtend_of_right_le (a := Real.HalfLine.zero) (b := natCast n)
          (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n) g.1 hxGe)
      _ = 0 := g.2
  exact hx hxZero

/-- The interval extension defines a compactly supported map on
`HalfLine`. -/
private lemma hasCompactSupport_extendZeroContinuousMap (n : ℕ) (g : zeroAtRight n) :
    HasCompactSupport (extendZeroContinuousMap n g) := by
  -- The extension is zero to the right of `natCast n`, so its support stays in a compact
  -- interval.
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_Icc : IsCompact (natInterval n))
    (support_extendZeroContinuousMap_subset n g)

/-- Extend an endpoint-zero interval map by zero on the tail. -/
def extendZero (n : ℕ) (g : zeroAtRight n) : C_c(HalfLine, ℝ) :=
  ⟨extendZeroContinuousMap n g, hasCompactSupport_extendZeroContinuousMap n g⟩

/-- On the interval, `extendZero` agrees with the original
interval map. -/
lemma extendZero_apply_of_mem {n : ℕ} (g : zeroAtRight n) {x : HalfLine}
    (hx : x ∈ natInterval n) :
    extendZero n g x = g.1 ⟨x, hx⟩ := by
  -- Inside the interval, `IccExtend` is just evaluation of the original map.
  simpa [extendZero, extendZeroContinuousMap] using
    (Set.IccExtend_of_mem (a := Real.HalfLine.zero) (b := natCast n)
          (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n) g.1 hx)

/-- On the tail, `extendZero` is identically zero. -/
lemma extendZero_apply_of_right_le {n : ℕ} (g : zeroAtRight n) {x : HalfLine}
    (hx : natCast n ≤ x) :
    extendZero n g x = 0 := by
  -- To the right of the interval, `IccExtend` stays equal to the top endpoint value, which is `0`.
  calc
    extendZero n g x = g.1 (natIntervalRight n) := by
      simpa [extendZero, extendZeroContinuousMap, natIntervalRight] using
        (Set.IccExtend_of_right_le (a := Real.HalfLine.zero) (b := natCast n)
          (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n) g.1 hx)
    _ = 0 := g.2

/-- Every endpoint-zero interval extension belongs to the corresponding
tail-zero piece. -/
lemma extendZero_mem_zeroTail (n : ℕ) (g : zeroAtRight n) :
    extendZero n g ∈ zeroTail n := by
  -- The extension is explicitly zero on the whole tail.
  intro x hx
  exact extendZero_apply_of_right_le g hx

/-- Restrict a tail-zero function to the corresponding endpoint-zero
interval subspace. -/
def restrictZeroTail (n : ℕ) (f : {f : C_c(HalfLine, ℝ) // f ∈ zeroTail n}) :
    zeroAtRight n :=
  ⟨ContinuousMap.restrict (natInterval n) (f.1 : C(HalfLine, ℝ)),
    restrict_mem_zeroAtRight f.2⟩

/-- Restricting the extension recovers the original interval map. -/
lemma restrictZeroTail_extendZero (n : ℕ) (g : zeroAtRight n) :
    restrictZeroTail n
      ⟨extendZero n g, extendZero_mem_zeroTail n g⟩ = g := by
  apply Subtype.ext
  ext x
  -- Restriction followed by interval extension is identity on the interval.
  simp [restrictZeroTail, extendZero_apply_of_mem, x.2]

/-- Extending the restriction recovers a tail-zero function. -/
lemma extendZero_restrictZeroTail (n : ℕ) (f : {f : C_c(HalfLine, ℝ) // f ∈ zeroTail n}) :
    extendZero n (restrictZeroTail n f) = f.1 := by
  ext x
  by_cases hx : x ∈ natInterval n
  · -- On the interval, the extension equals the original restricted function.
    rw [extendZero_apply_of_mem (restrictZeroTail n f) hx]
    simp [restrictZeroTail, ContinuousMap.restrict_apply]
  · -- Off the interval, the extension and the original function are both zero.
    have hxNotLe : ¬ x ≤ natCast n := by
      intro hxLe
      exact hx ⟨x.2, hxLe⟩
    have hxGe : natCast n ≤ x := le_of_not_ge hxNotLe
    rw [extendZero_apply_of_right_le (restrictZeroTail n f) hxGe, f.2 x hxGe]

/-- Extension by zero followed by the bounded-map inclusion preserves the supremum distance. -/
lemma isometry_toBoundedContinuousFunction_extendZero (n : ℕ) :
    Isometry fun g : zeroAtRight n =>
      CompactlySupportedContinuousMap.toBoundedContinuousFunction (extendZero n g) := by
  refine Isometry.of_dist_eq ?_
  intro g h
  apply le_antisymm
  · -- The extension cannot increase the sup distance because outside the interval both functions
    -- are zero.
    refine (BoundedContinuousFunction.dist_le dist_nonneg).2 ?_
    intro x
    by_cases hx : x ∈ natInterval n
    · rw [CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply,
        CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply,
        extendZero_apply_of_mem g hx, extendZero_apply_of_mem h hx]
      change dist (g.1 ⟨x, hx⟩) (h.1 ⟨x, hx⟩) ≤ dist g.1 h.1
      exact ContinuousMap.dist_apply_le_dist (f := g.1) (g := h.1) ⟨x, hx⟩
    · have hxGe : natCast n ≤ x := by
        have hxNotLe : ¬ x ≤ natCast n := by
          intro hxLe
          exact hx ⟨by
            change (0 : ℝ) ≤ (x : ℝ)
            exact x.2, hxLe⟩
        exact le_of_not_ge hxNotLe
      rw [CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply,
        CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply,
        extendZero_apply_of_right_le g hxGe, extendZero_apply_of_right_le h hxGe]
      simp
  · -- Evaluating the extensions on the interval recovers the original pointwise distances.
    change dist g.1 h.1 ≤
      dist
        (CompactlySupportedContinuousMap.toBoundedContinuousFunction (extendZero n g))
        (CompactlySupportedContinuousMap.toBoundedContinuousFunction (extendZero n h))
    refine (@ContinuousMap.dist_le_iff_of_nonempty (natInterval n) ℝ _ _ _
      g.1 h.1 _ ⟨natIntervalRight n⟩).2 ?_
    intro x
    have hx :=
      BoundedContinuousFunction.dist_coe_le_dist
        (f := CompactlySupportedContinuousMap.toBoundedContinuousFunction (extendZero n g))
        (g := CompactlySupportedContinuousMap.toBoundedContinuousFunction (extendZero n h))
        (x := (x : HalfLine))
    rw [CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply,
      CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply,
      extendZero_apply_of_mem g x.2, extendZero_apply_of_mem h x.2] at hx
    simpa using hx

/-- Extension by zero is continuous for the supremum topology on compactly supported maps. -/
lemma continuous_extendZero (n : ℕ) :
    @Continuous (zeroAtRight n) (C_c(HalfLine, ℝ)) _
      (supMetricSpace HalfLine ℝ).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (extendZero n) := by
  let t := (supMetricSpace HalfLine ℝ).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have hInducing : @Topology.IsInducing (C_c(HalfLine, ℝ)) (HalfLine →ᵇ ℝ)
      t _ toBoundedContinuousFunction :=
    Topology.IsInducing.induced toBoundedContinuousFunction
  exact (@Topology.IsInducing.continuous_iff _ _ _ (extendZero n) _ t _ _ hInducing).2
    (isometry_toBoundedContinuousFunction_extendZero n).continuous

/-- The `n`-tail-zero piece is exactly the range of
`extendZero n`. -/
lemma mem_range_extendZero_iff {n : ℕ} {f : C_c(HalfLine, ℝ)} :
    f ∈ Set.range (extendZero n) ↔ f ∈ zeroTail n := by
  constructor
  · rintro ⟨g, rfl⟩
    exact extendZero_mem_zeroTail n g
  · intro hf
    refine ⟨restrictZeroTail n ⟨f, hf⟩, ?_⟩
    simpa using extendZero_restrictZeroTail n ⟨f, hf⟩

/-- The maps vanishing on the closed tail starting at `n` form a separable set for the supremum
topology, as the range of the isometric extension from a separable interval-map space. -/
lemma isSeparable_zeroTail (n : ℕ) :
    @TopologicalSpace.IsSeparable (C_c(HalfLine, ℝ))
      (supMetricSpace HalfLine ℝ).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (zeroTail n) := by
  have hEq : Set.range (extendZero n) = zeroTail n :=
    Set.ext fun _ ↦ mem_range_extendZero_iff
  rw [← hEq]
  exact @TopologicalSpace.isSeparable_range (zeroAtRight n) (C_c(HalfLine, ℝ)) _
    (supMetricSpace HalfLine ℝ).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    inferInstance (extendZero n) (continuous_extendZero n)

/-- The supremum-norm space of compactly supported continuous real-valued functions on the
nonnegative real half-line is separable. -/
theorem separableSpace_Ici :
    @TopologicalSpace.SeparableSpace (C_c(HalfLine, ℝ))
      (supMetricSpace HalfLine ℝ).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  let t := (supMetricSpace HalfLine ℝ).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  apply (@TopologicalSpace.isSeparable_univ_iff (C_c(HalfLine, ℝ)) t).1
  have hCover : (⋃ n : ℕ, zeroTail n) = (Set.univ : Set (C_c(HalfLine, ℝ))) := by
    ext f
    constructor
    · intro _
      simp
    · intro _
      rcases exists_zero_tail f with ⟨n, hn⟩
      exact Set.mem_iUnion.2 ⟨n, hn⟩
  -- A compactly supported function belongs to some tail-zero piece, and each piece is separable.
  rw [← hCover]
  exact @TopologicalSpace.IsSeparable.iUnion (C_c(HalfLine, ℝ)) t ℕ _ zeroTail isSeparable_zeroTail

end

end CompactlySupportedContinuousMap
