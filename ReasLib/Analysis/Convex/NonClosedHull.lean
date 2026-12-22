/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import ReasLib.Topology.Algebra.Module.AffineMap
public import Mathlib.Analysis.Convex.Join
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# A closed set with a nonclosed convex hull

The convex hull of the horizontal axis and the point `(0, 1)` contains the
whole strip with second coordinate in `[0, 1)`. On the line at height one,
it contains only `(0, 1)`, so the hull misses the limit point `(1, 1)`.
An affine equivalence transfers this example to any affine line in the plane
together with a point outside it.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.9.
* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 17.
-/

namespace ReasLib.Analysis.Convex

open scoped Matrix

public section

section HorizontalLine


/-- Membership in the horizontal affine line through `(0, 0)` and `(1, 0)` means that the second
coordinate is `0`. -/
theorem mem_horizontalLine_iff {x : Fin 2 → ℝ} :
    x ∈ line[ℝ, (![0, 0] : Fin 2 → ℝ), (![1, 0] : Fin 2 → ℝ)] ↔ x 1 = 0 := by
  constructor
  · intro hx
    -- Expand line membership through the affine-line parameterization.
    -- Then read off the second coordinate of the resulting line-map point.
    rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx with ⟨r, hr⟩
    have hcoord : AffineMap.lineMap (![0, 0] : Fin 2 → ℝ) (![1, 0] : Fin 2 → ℝ) r 1 = x 1 := by
      simp [hr]
    simpa [AffineMap.pi_lineMap_apply, AffineMap.lineMap_apply_module] using hcoord.symm
  · intro hx
    -- A point with second coordinate `0` is reached by the line parameter `x 0`.
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ?_
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i
    · simp [AffineMap.pi_lineMap_apply, AffineMap.lineMap_apply_module]
    · simp [AffineMap.pi_lineMap_apply, hx]

/-- The point `(0, 1)` does not lie on the horizontal affine line through `(0, 0)` and `(1, 0)`.
-/
theorem offLinePoint_not_mem_horizontalLine :
    (![0, 1] : Fin 2 → ℝ) ∉ line[ℝ, (![0, 0] : Fin 2 → ℝ), (![1, 0] : Fin 2 → ℝ)] := by
  -- The second coordinate test immediately excludes `(![0, 1] : Fin 2 → ℝ)`.
  rw [mem_horizontalLine_iff]
  simp

/-- The convex hull of the horizontal line and the off-line point equals their convex join. -/
lemma convexHull_horizontalLine_union_point_eq_convexJoin :
    convexHull ℝ (line[ℝ, (![0, 0] : Fin 2 → ℝ), (![1, 0] : Fin 2 → ℝ)] ∪ {(![0, 1] : Fin 2 → ℝ)}) =
      convexJoin ℝ (line[ℝ, (![0, 0] : Fin 2 → ℝ), (![1, 0] : Fin 2 → ℝ)] : Set (Fin 2 → ℝ)) {(![0, 1] : Fin 2 → ℝ)} := by
  have hp0_mem : (![0, 0] : Fin 2 → ℝ) ∈ line[ℝ, (![0, 0] : Fin 2 → ℝ), (![1, 0] : Fin 2 → ℝ)] := left_mem_affineSpan_pair ℝ (![0, 0] : Fin 2 → ℝ) (![1, 0] : Fin 2 → ℝ)
  have hline_nonempty : (line[ℝ, (![0, 0] : Fin 2 → ℝ), (![1, 0] : Fin 2 → ℝ)] : Set (Fin 2 → ℝ)).Nonempty := ⟨(![0, 0] : Fin 2 → ℝ), hp0_mem⟩
  have hline_convex : Convex ℝ (line[ℝ, (![0, 0] : Fin 2 → ℝ), (![1, 0] : Fin 2 → ℝ)] : Set (Fin 2 → ℝ)) :=
    AffineSubspace.convex _
  -- Normalize the hull with the canonical convex-hull-of-union formula.
  ext x
  rw [convexHull_union hline_nonempty (Set.singleton_nonempty (![0, 1] : Fin 2 → ℝ)), convexHull_singleton]
  rw [mem_convexJoin, mem_convexJoin]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    have hx' : x ∈ (line[ℝ, (![0, 0] : Fin 2 → ℝ), (![1, 0] : Fin 2 → ℝ)] : Set (Fin 2 → ℝ)) := by
      rw [hline_convex.convexHull_eq] at hx
      exact hx
    exact ⟨x, hx', y, hy, hxy⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    have hx' : x ∈ convexHull ℝ (line[ℝ, (![0, 0] : Fin 2 → ℝ), (![1, 0] : Fin 2 → ℝ)] : Set (Fin 2 → ℝ)) := by
      rw [hline_convex.convexHull_eq]
      exact hx
    exact ⟨x, hx', y, hy, hxy⟩

/-- Every point `![a, t]` with `0 ≤ t < 1` lies in the convex hull of the horizontal line and the point `(0, 1)`. -/
lemma verticalPoint_mem_horizontalLine_point_convexHull (a t : ℝ) (ht_nonneg : 0 ≤ t) (ht_lt : t < 1) :
    (![a, t] : Fin 2 → ℝ) ∈ convexHull ℝ (line[ℝ, (![0, 0] : Fin 2 → ℝ), (![1, 0] : Fin 2 → ℝ)] ∪ {(![0, 1] : Fin 2 → ℝ)}) := by
  have hden_pos : 0 < 1 - t := by
    linarith
  have hden_ne : 1 - t ≠ 0 := ne_of_gt hden_pos
  have hy_line : (![a / (1 - t), 0] : Fin 2 → ℝ) ∈ line[ℝ, (![0, 0] : Fin 2 → ℝ), (![1, 0] : Fin 2 → ℝ)] := by
    -- The chosen line point lies on the horizontal line because its second coordinate is `0`.
    rw [mem_horizontalLine_iff]
    simp
  have hq_mem : (![0, 1] : Fin 2 → ℝ) ∈ ({(![0, 1] : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) := by
    simp
  have ht_le : t ≤ 1 := by
    linarith
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_nonneg, ht_le⟩
  have hlineMap :
      AffineMap.lineMap (![a / (1 - t), 0] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) t = (![a, t] : Fin 2 → ℝ) := by
    -- Compute the segment point coordinatewise.
    ext i
    fin_cases i
    · simp [AffineMap.pi_lineMap_apply, AffineMap.lineMap_apply_module]
      field_simp [hden_ne]
    · simp [AffineMap.pi_lineMap_apply, AffineMap.lineMap_apply_module]
  have hsegment :
      AffineMap.lineMap (![a / (1 - t), 0] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) t ∈
        segment ℝ (![a / (1 - t), 0] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) :=
    lineMap_mem_segment ℝ (![a / (1 - t), 0] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) ht_mem
  have htarget :
      (![a, t] : Fin 2 → ℝ) ∈ segment ℝ (![a / (1 - t), 0] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) := hlineMap ▸ hsegment
  -- After rewriting the hull as a convex join, the segment witness finishes the membership proof.
  rw [convexHull_horizontalLine_union_point_eq_convexJoin, mem_convexJoin]
  exact ⟨![a / (1 - t), 0], hy_line, (![0, 1] : Fin 2 → ℝ), hq_mem, htarget⟩

/-- The only point of the convex hull whose second coordinate is `1` is the point `(0, 1)`. -/
lemma eq_offLinePoint_of_mem_horizontalLine_point_convexHull_of_second_eq_one {x : Fin 2 → ℝ}
    (hx : x ∈ convexHull ℝ (line[ℝ, (![0, 0] : Fin 2 → ℝ), (![1, 0] : Fin 2 → ℝ)] ∪ {(![0, 1] : Fin 2 → ℝ)})) (hx1 : x 1 = 1) : x = (![0, 1] : Fin 2 → ℝ) := by
  rw [convexHull_horizontalLine_union_point_eq_convexJoin, mem_convexJoin] at hx
  rcases hx with ⟨y, hy, z, hz, hxseg⟩
  have hzq : z = (![0, 1] : Fin 2 → ℝ) := by
    simpa using hz
  subst hzq
  rw [segment_eq_image_lineMap] at hxseg
  rcases hxseg with ⟨t, ht, rfl⟩
  have hy_second_zero : y 1 = 0 := (mem_horizontalLine_iff.mp hy)
  have hsecond :
      (AffineMap.lineMap y (![0, 1] : Fin 2 → ℝ) t : Fin 2 → ℝ) 1 = 1 := by
    simpa using hx1
  have ht_eq_one : t = 1 := by
    -- The second coordinate along the segment is exactly the parameter `t`.
    simpa [hy_second_zero, AffineMap.pi_lineMap_apply, AffineMap.lineMap_apply_module] using
      hsecond
  subst ht_eq_one
  -- At parameter `1`, the segment endpoint is `(![0, 1] : Fin 2 → ℝ)`.
  simp [AffineMap.lineMap_apply_one]

/-- The convex hull of the horizontal affine line in `ℝ²` together with an off-line point is not closed. -/
theorem horizontalLine_point_convexHull_not_closed :
    ¬ IsClosed (convexHull ℝ (line[ℝ, (![0, 0] : Fin 2 → ℝ), (![1, 0] : Fin 2 → ℝ)] ∪ {(![0, 1] : Fin 2 → ℝ)})) := by
  intro hclosed
  let u : ℕ → Fin 2 → ℝ := fun n ↦ ![1, (n : ℝ) / ((n : ℝ) + 1)]
  have hu_mem : ∀ n, u n ∈ convexHull ℝ (line[ℝ, (![0, 0] : Fin 2 → ℝ), (![1, 0] : Fin 2 → ℝ)] ∪ {(![0, 1] : Fin 2 → ℝ)}) := by
    intro n
    have hden_pos : 0 < (n : ℝ) + 1 := by
      positivity
    have hnum_nonneg : 0 ≤ (n : ℝ) := by
      positivity
    have hu_nonneg : 0 ≤ (n : ℝ) / ((n : ℝ) + 1) := by
      exact div_nonneg hnum_nonneg hden_pos.le
    have hnum_lt_den : (n : ℝ) < (n : ℝ) + 1 := by
      linarith
    have hu_lt_one : (n : ℝ) / ((n : ℝ) + 1) < 1 := by
      exact (div_lt_one hden_pos).2 hnum_lt_den
    -- Every point on this approximating sequence lies in the hull by the vertical-point helper.
    simpa [u] using verticalPoint_mem_horizontalLine_point_convexHull 1
      ((n : ℝ) / ((n : ℝ) + 1)) hu_nonneg hu_lt_one
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds (![1, 1] : Fin 2 → ℝ)) := by
    have hnat_shift_tendsto : Filter.Tendsto (fun n : ℕ ↦ n + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_add_atTop_nat 1
    have hden_tendsto :
        Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      by
        convert
          (tendsto_natCast_atTop_atTop.comp hnat_shift_tendsto :
            Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop) using 1
        funext n
        norm_num
    have hinv_tendsto :
        Filter.Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹)) Filter.atTop (nhds 0) :=
      hden_tendsto.inv_tendsto_atTop
    have hsecond_tendsto :
        Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := by
      -- Rewrite the second coordinate as `1 - ((n : ℝ) + 1)⁻¹`.
      have hrewrite :
          (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) =
            fun n : ℕ ↦ 1 - (((n : ℝ) + 1)⁻¹) := by
        funext n
        have hden_ne : (n : ℝ) + 1 ≠ 0 := by
          positivity
        calc
          (n : ℝ) / ((n : ℝ) + 1) = (((n : ℝ) + 1) - 1) / ((n : ℝ) + 1) := by ring
          _ = 1 - (((n : ℝ) + 1)⁻¹) := by
            field_simp [hden_ne]
      rw [hrewrite]
      simpa using tendsto_const_nhds.sub hinv_tendsto
    -- Check convergence coordinatewise in the product topology on `Fin 2 → ℝ`.
    refine tendsto_pi_nhds.2 ?_
    intro i
    fin_cases i
    · simp [u]
    · simpa [u] using hsecond_tendsto
  have hlimit_mem :
      (![1, 1] : Fin 2 → ℝ) ∈ convexHull ℝ (line[ℝ, (![0, 0] : Fin 2 → ℝ), (![1, 0] : Fin 2 → ℝ)] ∪ {(![0, 1] : Fin 2 → ℝ)}) :=
    hclosed.mem_of_tendsto hu_tendsto (Filter.Eventually.of_forall hu_mem)
  have hlimit_second : ((![1, 1] : Fin 2 → ℝ) 1) = 1 := by
    simp
  have hlimit_eq_q :
      (![1, 1] : Fin 2 → ℝ) = (![0, 1] : Fin 2 → ℝ) :=
    eq_offLinePoint_of_mem_horizontalLine_point_convexHull_of_second_eq_one hlimit_mem hlimit_second
  have hfirst : ((![1, 1] : Fin 2 → ℝ) 0) = (![0, 1] : Fin 2 → ℝ) 0 := by
    simpa using congrArg (fun x : Fin 2 → ℝ ↦ x 0) hlimit_eq_q
  simp at hfirst

open scoped Topology
open Filter

private def horizontalAxis : Set (Fin 2 → Real) := {x | x 1 = 0}
private def axisOffPoint : Fin 2 → Real := ![0, 1]
private def axisSequencePoint (k : Nat) : Fin 2 → Real := ![(k + 1 : Real), 0]
private noncomputable def axisHullSequence (k : Nat) : Fin 2 → Real :=
  (1 - (1 / (k + 1 : Real))) • axisOffPoint + (1 / (k + 1 : Real)) • axisSequencePoint k
private def axisHullLimit : Fin 2 → Real := ![1, 1]

/-- The x-axis union the point `(0,1)` is closed in `Fin 2 → ℝ`. -/
private lemma isClosed_horizontalAxis_union_point :
    IsClosed (horizontalAxis ∪ {axisOffPoint}) := by
  have hxAxis : IsClosed horizontalAxis := by
    have hcont : Continuous (fun x : Fin 2 → Real => x 1) := continuous_apply 1
    have hconst : Continuous (fun _ : Fin 2 → Real => (0 : Real)) := continuous_const
    simpa [horizontalAxis] using (isClosed_eq hcont hconst)
  simpa using hxAxis.union (isClosed_singleton : IsClosed ({axisOffPoint} : Set (Fin 2 → Real)))

/-- The explicit convex-combination sequence lies in the convex hull. -/
private lemma axisHullSequence_mem_convexHull :
    ∀ k, axisHullSequence k ∈ convexHull ℝ (horizontalAxis ∪ {axisOffPoint}) := by
  classical
  intro k
  have ht_nonneg : 0 ≤ (1 / (k + 1 : Real)) := by
    have hkpos : (0 : Real) < (k + 1 : Real) := by
      exact_mod_cast (Nat.succ_pos k)
    exact le_of_lt (one_div_pos.mpr hkpos)
  have ht_le : (1 / (k + 1 : Real)) ≤ 1 := by
    have hle : (1 : Real) ≤ (k + 1 : Real) := by
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le k))
    have ha : (0 : Real) < (1 : Real) := by norm_num
    simpa using (one_div_le_one_div_of_le ha hle)
  have ha : 0 ≤ (1 - (1 / (k + 1 : Real))) := sub_nonneg.mpr ht_le
  have hab : (1 - (1 / (k + 1 : Real))) + (1 / (k + 1 : Real)) = 1 := by
    ring
  have hconv := convex_convexHull ℝ (horizontalAxis ∪ {axisOffPoint})
  have hp : axisOffPoint ∈ convexHull ℝ (horizontalAxis ∪ {axisOffPoint}) :=
    subset_convexHull ℝ _ (Or.inr (Set.mem_singleton _))
  have hq : axisSequencePoint k ∈ convexHull ℝ (horizontalAxis ∪ {axisOffPoint}) :=
    subset_convexHull ℝ _ (Or.inl (by simp [horizontalAxis, axisSequencePoint]))
  exact hconv hp hq ha ht_nonneg hab

/-- The explicit sequence converges to `(1,1)`. -/
private lemma tendsto_axisHullSequence : Tendsto axisHullSequence atTop (𝓝 axisHullLimit) := by
  refine tendsto_pi_nhds.2 ?_
  intro i
  fin_cases i
  ·
    have hconst : Tendsto (fun _ : Nat => (1 : Real)) atTop (𝓝 (1 : Real)) :=
      tendsto_const_nhds
    have h0 : (fun k : Nat => axisHullSequence k 0) = fun _ => (1 : Real) := by
      funext k
      have hk : (k + 1 : Real) ≠ 0 := by
        exact_mod_cast (Nat.succ_ne_zero k)
      simp [axisHullSequence, axisOffPoint, axisSequencePoint, hk]
    simp [axisHullLimit, h0]
  ·
    have hdiv :
        Tendsto (fun k : Nat => (1 : Real) / ((k : Real) + 1)) atTop (𝓝 (0 : Real)) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun k : Nat => (1 : Real) / ((k : Real) + 1)) atTop (𝓝 (0 : Real)))
    have hdiv' :
        Tendsto (fun k : Nat => (1 : Real) / (k + 1 : Real)) atTop (𝓝 (0 : Real)) := by
      simpa using hdiv
    have hconst : Tendsto (fun _ : Nat => (1 : Real)) atTop (𝓝 (1 : Real)) :=
      tendsto_const_nhds
    have hsub :
        Tendsto (fun k : Nat => (1 : Real) - (1 : Real) / (k + 1 : Real)) atTop
          (𝓝 (1 - 0)) :=
      hconst.sub hdiv'
    simpa [axisHullSequence, axisOffPoint, axisSequencePoint, axisHullLimit] using hsub

/-- The limit point `(1,1)` is not in the convex hull of the x-axis union `(0,1)`. -/
private lemma axisHullLimit_not_mem_convexHull :
    axisHullLimit ∉ convexHull ℝ (horizontalAxis ∪ {axisOffPoint}) := by
  intro hmem
  have haxis : horizontalAxis =
      (line[ℝ, (![0, 0] : Fin 2 → ℝ), (![1, 0] : Fin 2 → ℝ)] : Set (Fin 2 → ℝ)) :=
    Set.ext fun _ => mem_horizontalLine_iff.symm
  rw [haxis] at hmem
  have heq := eq_offLinePoint_of_mem_horizontalLine_point_convexHull_of_second_eq_one
    hmem (by simp [axisHullLimit])
  have hzero := congrArg (fun x : Fin 2 → ℝ => x 0) heq
  norm_num [axisHullLimit, axisOffPoint] at hzero

/-- Some closed subset of finite-dimensional real coordinate space has a nonclosed convex hull. -/
theorem exists_isClosed_not_isClosed_convexHull :
    ∃ (n : Nat) (S : Set (Fin n → Real)), IsClosed S ∧ ¬ IsClosed (convexHull ℝ S) := by
  classical
  refine ⟨2, horizontalAxis ∪ {axisOffPoint}, ?_, ?_⟩
  · simpa using isClosed_horizontalAxis_union_point
  · intro hclosed
    have hzmem :
        ∀ k, axisHullSequence k ∈ convexHull ℝ (horizontalAxis ∪ {axisOffPoint}) :=
      axisHullSequence_mem_convexHull
    have hzlim : Tendsto axisHullSequence atTop (𝓝 axisHullLimit) :=
      tendsto_axisHullSequence
    have hlimmem :
        axisHullLimit ∈ convexHull ℝ (horizontalAxis ∪ {axisOffPoint}) :=
      hclosed.mem_of_tendsto hzlim (Filter.Eventually.of_forall hzmem)
    exact axisHullLimit_not_mem_convexHull hlimmem

/-- An affine equivalence sending an affine line to the x-axis and a point off the line to `(0,1)`. -/
theorem exists_affineEquiv_line_point_normalForm
    {L : AffineSubspace Real (Fin 2 → Real)} {p : Fin 2 → Real}
    (hL : Module.finrank Real L.direction = 1) (hp : p ∉ (L : Set (Fin 2 → Real))) :
    ∃ e : (Fin 2 → Real) ≃ᵃ[Real] (Fin 2 → Real),
      e '' (L : Set (Fin 2 → Real)) = {x : Fin 2 → ℝ | x 1 = 0} ∧ e p = ![0, 1] := by
  classical
  have hLne : L ≠ ⊥ := by
    intro hbot
    have hdim : Module.finrank Real L.direction = 0 := by
      simp [hbot, AffineSubspace.direction_bot]
    rw [hL] at hdim
    exact (Nat.succ_ne_zero 0) hdim
  rcases (AffineSubspace.nonempty_iff_ne_bot L).2 hLne with ⟨x0, hx0L⟩
  have hdir_ne_bot : (L.direction : Submodule Real (Fin 2 → Real)) ≠ ⊥ := by
    intro hbot
    have hdim : Module.finrank Real L.direction = 0 := by
      simp [hbot]
    rw [hL] at hdim
    exact (Nat.succ_ne_zero 0) hdim
  rcases (Submodule.ne_bot_iff _).1 hdir_ne_bot with ⟨v, hvdir, hv0⟩
  let w : Fin 2 → Real := p -ᵥ x0
  have hw0 : w ≠ 0 := by
    intro hw0
    have hpL : p ∈ (L : Set (Fin 2 → Real)) := by
      have hp_eq : p = x0 := by
        simpa [w] using (vsub_eq_zero_iff_eq.1 hw0)
      simpa [hp_eq] using hx0L
    exact hp hpL
  have hw_not_dir : w ∉ L.direction := by
    intro hw
    have hpL : p ∈ (L : Set (Fin 2 → Real)) := by
      have hw' := (AffineSubspace.vadd_mem_iff_mem_direction (s := L) w hx0L).2 hw
      simpa [w, vsub_vadd] using hw'
    exact hp hpL
  let f : Fin 2 → Fin 2 → Real := fun i => if i = 0 then v else w
  have hlin : LinearIndependent Real f := by
    refine (linearIndependent_fin2 (K := Real) (V := Fin 2 → Real) (f := f)).2 ?_
    refine ⟨?_, ?_⟩
    · simpa [f] using hw0
    · intro a
      by_cases ha : a = 0
      · simpa [f, ha, eq_comm] using hv0
      · intro h
        have hw' : w = (a⁻¹ : Real) • v := by
          calc
            w = (a⁻¹ : Real) • (a • w) := by
              simpa using (inv_smul_smul₀ ha w).symm
            _ = (a⁻¹ : Real) • v := by
              simpa [f] using congrArg (fun z => (a⁻¹ : Real) • z) h
        have hwdir : w ∈ L.direction := by
          simpa [hw'] using (L.direction.smul_mem (a⁻¹) hvdir)
        exact (hw_not_dir hwdir).elim
  have hspan_finrank :
      Module.finrank Real (Submodule.span Real (Set.range f)) = 2 := by
    simpa using
      (finrank_span_eq_card (R := Real) (M := Fin 2 → Real) (b := f) hlin)
  have hspan_top : Submodule.span Real (Set.range f) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hV : Module.finrank Real (Fin 2 → Real) = 2 := by
      simp
    simpa [hV] using hspan_finrank
  have hsp : (⊤ : Submodule Real (Fin 2 → Real)) ≤ Submodule.span Real (Set.range f) := by
    simp [hspan_top]
  let b : Module.Basis (Fin 2) Real (Fin 2 → Real) := Module.Basis.mk hlin hsp
  have hv : v = b 0 := by
    simp [b, f]
  have hw : w = b 1 := by
    simp [b, f]
  let A : (Fin 2 → Real) ≃ₗ[Real] (Fin 2 → Real) := b.equivFun
  have Av : A v = ![(1 : Real), 0] := by
    ext i
    fin_cases i <;> simp [A, hv, Module.Basis.equivFun_self]
  have Aw : A w = ![(0 : Real), 1] := by
    ext i
    fin_cases i <;> simp [A, hw, Module.Basis.equivFun_self]
  let e : (Fin 2 → Real) ≃ᵃ[Real] (Fin 2 → Real) :=
    AffineEquiv.ofLinearEquiv A x0 0
  have hdir_eq : (Real ∙ v) = L.direction := by
    apply Submodule.eq_of_le_of_finrank_eq
    · intro x hx
      rcases (Submodule.mem_span_singleton).1 hx with ⟨a, rfl⟩
      exact L.direction.smul_mem a hvdir
    · have hvdim : Module.finrank Real (Real ∙ v) = 1 := by
        simpa using (finrank_span_singleton (K := Real) (v := v) hv0)
      simpa [hL] using hvdim
  have hLimage : e '' (L : Set (Fin 2 → Real)) = horizontalAxis := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy_dir : y -ᵥ x0 ∈ L.direction :=
        AffineSubspace.vsub_mem_direction hy hx0L
      have hy_dir' : y -ᵥ x0 ∈ (Real ∙ v) := by
        simpa [hdir_eq] using hy_dir
      rcases (Submodule.mem_span_singleton).1 hy_dir' with ⟨a, ha⟩
      have hx' : e y = a • ![(1 : Real), 0] := by
        calc
          e y = A (y -ᵥ x0) +ᵥ (0 : Fin 2 → Real) := by
            simp [e, AffineEquiv.ofLinearEquiv_apply]
          _ = A (a • v) +ᵥ (0 : Fin 2 → Real) := by
            simp [ha]
          _ = a • ![(1 : Real), 0] := by
            simp [A, Av, vadd_eq_add]
      simp [horizontalAxis, hx']
    · intro hx
      have hx1 : x 1 = 0 := by simpa [horizontalAxis] using hx
      let a : Real := x 0
      have hx_eq : x = a • ![(1 : Real), 0] := by
        ext i
        fin_cases i
        · simp [a]
        · simp [a, hx1]
      have hmem : a • v ∈ L.direction := by
        exact L.direction.smul_mem a hvdir
      have hxL : a • v +ᵥ x0 ∈ (L : Set (Fin 2 → Real)) :=
        AffineSubspace.vadd_mem_of_mem_direction hmem hx0L
      refine ⟨a • v +ᵥ x0, hxL, ?_⟩
      calc
        e (a • v +ᵥ x0) = A (a • v) +ᵥ (0 : Fin 2 → Real) := by
          simp [e, AffineEquiv.ofLinearEquiv_apply]
        _ = a • ![(1 : Real), 0] := by
          simp [A, Av, vadd_eq_add]
        _ = x := by
          simp [hx_eq]
  have hpimage : e p = axisOffPoint := by
    calc
      e p = A w +ᵥ (0 : Fin 2 → Real) := by
        simp [e, AffineEquiv.ofLinearEquiv_apply, w]
      _ = axisOffPoint := by
        simp [Aw, axisOffPoint, vadd_eq_add]
  exact ⟨e, hLimage, hpimage⟩


/-- The convex hull of an affine line in ℝ² together with a point off the line is not closed. -/
theorem not_isClosed_convexHull_line_union_singleton
    {L : AffineSubspace ℝ (Fin 2 → ℝ)} {p : Fin 2 → ℝ}
    (hL : Module.finrank ℝ L.direction = 1) (hp : p ∉ (L : Set (Fin 2 → ℝ))) :
    ¬ IsClosed (convexHull ℝ ((L : Set (Fin 2 → ℝ)) ∪ {p})) := by
  intro hclosed
  obtain ⟨e, hline, hpoint⟩ := exists_affineEquiv_line_point_normalForm hL hp
  have haxis : {x : Fin 2 → ℝ | x 1 = 0} =
      (line[ℝ, (![0, 0] : Fin 2 → ℝ), (![1, 0] : Fin 2 → ℝ)] : Set (Fin 2 → ℝ)) :=
    Set.ext fun _ => mem_horizontalLine_iff.symm
  have himage : IsClosed (e '' convexHull ℝ ((L : Set (Fin 2 → ℝ)) ∪ {p})) :=
    e.toContinuousAffineEquiv.toHomeomorph.isClosed_image.mpr hclosed
  change IsClosed (e.toAffineMap '' convexHull ℝ ((L : Set (Fin 2 → ℝ)) ∪ {p})) at himage
  rw [AffineMap.image_convexHull, Set.image_union, Set.image_singleton] at himage
  change IsClosed (convexHull ℝ ((e '' (L : Set (Fin 2 → ℝ))) ∪ {e p})) at himage
  rw [hline, haxis, hpoint] at himage
  exact horizontalLine_point_convexHull_not_closed himage

end HorizontalLine

end

end ReasLib.Analysis.Convex
