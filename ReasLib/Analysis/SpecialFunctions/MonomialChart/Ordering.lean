/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.SpecialFunctions.MonomialChart.PowerCone
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.LinearCombination

/-!
# Ordering exponents by monomial charts

A finite family of exponent vectors becomes a coordinatewise chain after
pullback on each chart of a finite cover of the closed cube. The construction
first orders pairs by refining along opposite power cones, then iterates the
refinement, using monotonicity to preserve previous comparisons.

A finite coinitial subset of a nonempty support yields a least transformed
exponent once the chart orders that subset. Pullback also preserves
well-foundedness of the coordinate supports.
-/

public section

namespace Real

/-- Ramifying by the two opposing exponent differences
aligns the radial orders of a crossing pair. The ratio coordinate then strictly
orders the pair. -/
lemma crossing_exponents_radial_eq_ratio_lt {leftX leftY rightX rightY : ℝ}
    (hX : leftX < rightX) (hY : rightY < leftY) :
    let radial := fun x y ↦ (rightX - leftX)⁻¹ * x + (leftY - rightY)⁻¹ * y
    radial leftX leftY = radial rightX rightY ∧
      (leftY - rightY)⁻¹ * rightY < (leftY - rightY)⁻¹ * leftY := by
  -- On taking the radial difference, the two changes are `1` and `-1`.
  dsimp only
  have hx := sub_pos.mpr hX
  have hy := sub_pos.mpr hY
  have hxUnit := inv_mul_cancel₀ hx.ne'
  have hyUnit := inv_mul_cancel₀ hy.ne'
  exact ⟨by linear_combination hyUnit - hxUnit, mul_lt_mul_of_pos_left hY (inv_pos.mpr hy)⟩

end Real

namespace MonomialCubeChart

/-- The finite set of coordinates where two exponent vectors differ. -/
@[expose] noncomputable def exponent_diff_support {ι : Type*} [Fintype ι]
    (u v : ι → ℝ) : Finset ι := Finset.univ.filter fun k ↦ u k ≠ v k

/-- Membership in the support is coordinate inequality. -/
lemma mem_exponent_diff_support {ι : Type*} [Fintype ι] {u v : ι → ℝ} {k : ι} :
    k ∈ exponent_diff_support u v ↔ u k ≠ v k := by
  -- The full coordinate set imposes no additional constraint.
  simp only [exponent_diff_support, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The support does not depend on the order of the two vectors. -/
lemma exponent_diff_support_comm {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    exponent_diff_support u v = exponent_diff_support v u := by
  -- Reverse pointwise inequality.
  ext k
  simp only [mem_exponent_diff_support, ne_comm]

/-- A crossing pair loses exactly the radial coordinate
from its difference support. The opposite chart follows by exchanging both vectors
and both coordinates. -/
lemma exponent_diff_support_cone {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) {u v : ι → ℝ} (hi : u i < v i) (hj : v j < u j) :
    let c := MonomialCubeChart.cone hij (sub_pos.mpr hi) (sub_pos.mpr hj)
    exponent_diff_support (c.pullback u) (c.pullback v) =
      (exponent_diff_support u v).erase i := by
  dsimp only
  obtain ⟨hRadial, hRatio⟩ := Real.crossing_exponents_radial_eq_ratio_lt hi hj
  -- The ratio remains unequal, and all entries other than these two are unchanged.
  ext k
  rw [Finset.mem_erase, mem_exponent_diff_support, mem_exponent_diff_support]
  change MonomialCubeChart.cone_exponent i j (v i - u i) (u j - v j) u k ≠
    MonomialCubeChart.cone_exponent i j (v i - u i) (u j - v j) v k ↔ k ≠ i ∧ u k ≠ v k
  by_cases hki : k = i
  · subst k
    simp only [MonomialCubeChart.cone_exponent, ite_true, hRadial, ne_self_iff_false, false_and]
  · by_cases hkj : k = j
    · subst k
      rw [and_iff_right hki]
      refine ⟨fun _ ↦ hj.ne', fun _ ↦ ?_⟩
      simpa only [MonomialCubeChart.cone_exponent, hki, ite_false, ite_true] using hRatio.ne'
    · simp only [MonomialCubeChart.cone_exponent, hki, hkj, ite_false,
        and_iff_right hki]

/-- Two complementary power cones cover the entire closed cube. -/
private lemma covers_opposite_cones {ι : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq (MonomialCubeChart ι)] {i j : ι} (hij : i ≠ j) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    MonomialCubeChart.Covers {MonomialCubeChart.cone hij ha hb,
      MonomialCubeChart.cone (Ne.symm hij) hb ha} := by
  -- At equality either chart works, including the zero vertex.
  intro x hx
  rcases le_total (x j ^ b) (x i ^ a) with h | h
  · obtain ⟨y, hy, hxy⟩ := MonomialCubeChart.exists_cone_preimage hij ha hb hx h
    exact ⟨_, Finset.mem_insert_self _ _, y, hy, hxy⟩
  · obtain ⟨y, hy, hxy⟩ := MonomialCubeChart.exists_cone_preimage (Ne.symm hij) hb ha hx h
    exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), y, hy, hxy⟩

/-- Two exponent vectors can be ordered on a finite cube cover. The descent rank
is the finite support of the difference of the two exponent vectors. -/
lemma exists_cover_ordering_pair {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    ∃ charts : Finset (MonomialCubeChart ι), MonomialCubeChart.Covers charts ∧
      ∀ c ∈ charts, c.pullback u ≤ c.pullback v ∨ c.pullback v ≤ c.pullback u := by
  classical
  -- Recur on the difference support of this pair. Monotonicity preserves
  -- previously established comparisons during subsequent refinements.
  generalize hr : exponent_diff_support u v = rank
  induction rank using Finset.strongInductionOn generalizing u v
  next rank ih =>
    by_cases hComparable : u ≤ v ∨ v ≤ u
    · refine ⟨{MonomialCubeChart.id}, fun x hx ↦ ⟨_, Finset.mem_singleton_self _, x, hx, rfl⟩, ?_⟩
      intro c hc
      obtain rfl := Finset.mem_singleton.mp hc
      exact hComparable
    obtain ⟨i, hi : u i < v i⟩ : ∃ i, u i < v i := by
      by_contra! h
      exact hComparable (Or.inr h)
    obtain ⟨j, hj : v j < u j⟩ : ∃ j, v j < u j := by
      by_contra! h
      exact hComparable (Or.inl h)
    have hij : i ≠ j := fun eq ↦ hi.asymm (eq ▸ hj)
    let first := MonomialCubeChart.cone hij (sub_pos.mpr hi) (sub_pos.mpr hj)
    let second := MonomialCubeChart.cone (Ne.symm hij) (sub_pos.mpr hj) (sub_pos.mpr hi)
    have hCover : MonomialCubeChart.Covers {first, second} := covers_opposite_cones hij _ _
    have hSmaller (c : MonomialCubeChart ι) (hc : c ∈ ({first, second} : Finset _)) :
        exponent_diff_support (c.pullback u) (c.pullback v) ⊂ rank := by
      -- Each child erases its own radial coordinate from the old support.
      rcases Finset.mem_insert.mp hc with rfl | hc
      · rw [exponent_diff_support_cone hij hi hj, hr]
        exact Finset.erase_ssubset (hr ▸ mem_exponent_diff_support.mpr hi.ne)
      obtain rfl := Finset.mem_singleton.mp hc
      rw [exponent_diff_support_comm (second.pullback u),
        exponent_diff_support_cone (Ne.symm hij) hj hi,
        exponent_diff_support_comm v, hr]
      exact Finset.erase_ssubset (hr ▸ mem_exponent_diff_support.mpr hj.ne')
    have hNext (c : MonomialCubeChart ι) : ∃ charts : Finset (MonomialCubeChart ι),
        (c ∈ ({first, second} : Finset _) → MonomialCubeChart.Covers charts ∧
          ∀ d ∈ charts, d.pullback (c.pullback u) ≤ d.pullback (c.pullback v) ∨
            d.pullback (c.pullback v) ≤ d.pullback (c.pullback u)) := by
      by_cases hc : c ∈ ({first, second} : Finset _)
      · obtain ⟨cs, hcs⟩ := ih _ (hSmaller c hc) (u := c.pullback u) (v := c.pullback v) rfl
        exact ⟨cs, fun _ ↦ hcs⟩
      · exact ⟨∅, fun h ↦ (hc h).elim⟩
    choose next hNext using hNext
    refine ⟨({first, second} : Finset _).biUnion fun c ↦ (next c).image c.comp,
      MonomialCubeChart.covers_comp hCover (fun c hc ↦ (hNext c hc).1), ?_⟩
    intro c hc
    obtain ⟨d, hd, hcd⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hcd
    exact (hNext d hd).2 e he

/-- To cover where one monomial is strictly smaller
than another, retain only the ordered charts where its exponent is larger. -/
lemma exists_cover_of_strict_comparison {ι : Type*} [Fintype ι] {small large : ι → ℝ}
    (hSmall : 0 ≤ small) (hLarge : 0 ≤ large) :
    ∃ charts : Finset (MonomialCubeChart ι),
      (∀ chart ∈ charts, chart.pullback small ≤ chart.pullback large) ∧
      ∀ x ∈ Set.Icc (0 : ι → ℝ) 1,
        (∏ i, x i ^ large i) < (∏ i, x i ^ small i) →
        ∃ chart ∈ charts, ∃ y ∈ Set.Icc 0 1, chart.param y = x := by
  classical
  obtain ⟨charts, hCover, hOrder⟩ := exists_cover_ordering_pair small large
  refine ⟨charts.filter (fun chart ↦ chart.pullback small ≤ chart.pullback large),
    fun chart hc ↦ (Finset.mem_filter.mp hc).2, ?_⟩
  intro x hx hStrict
  obtain ⟨chart, hc, y, hy, hImage⟩ := hCover x hx
  refine ⟨chart, Finset.mem_filter.mpr ⟨hc, ?_⟩, y, hy, hImage⟩
  rcases hOrder chart hc with hGood | hReverse
  · exact hGood
  · -- The reverse order would give the opposite value inequality on the closed cube.
    exfalso
    refine (not_le_of_gt hStrict) ?_
    rw [← hImage, chart.monomial hy hSmall, chart.monomial hy hLarge]
    exact Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (hy.1 i) _)
      (fun i _ ↦ Real.rpow_le_rpow_of_exponent_ge' (hy.1 i) (hy.2 i)
        (chart.pullback_nonneg hLarge i) (hReverse i))

/-- Comparisons for a finite list of pairs can be imposed
simultaneously on a finite closed-cube cover. -/
private lemma exists_cover_ordering_pairs {ι : Type*} [Fintype ι]
    (pairs : Finset ((ι → ℝ) × (ι → ℝ))) :
    ∃ charts : Finset (MonomialCubeChart ι), MonomialCubeChart.Covers charts ∧
      ∀ c ∈ charts, ∀ p ∈ pairs,
        c.pullback p.1 ≤ c.pullback p.2 ∨ c.pullback p.2 ≤ c.pullback p.1 := by
  classical
  induction pairs using Finset.induction_on with
  | empty =>
    exact ⟨{MonomialCubeChart.id}, fun x hx ↦ ⟨_, Finset.mem_singleton_self _, x, hx, rfl⟩,
      fun _ _ _ hp ↦ (Finset.notMem_empty _ hp).elim⟩
  | insert p pairs _ ih =>
    obtain ⟨charts, hCover, hOld⟩ := ih
    choose next hNext hNew using fun c : MonomialCubeChart ι ↦
      exists_cover_ordering_pair (c.pullback p.1) (c.pullback p.2)
    refine ⟨charts.biUnion fun c ↦ (next c).image c.comp,
      MonomialCubeChart.covers_comp hCover fun c _ ↦ hNext c, ?_⟩
    intro c hc q hq
    obtain ⟨d, hd, hcd⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hcd
    -- The new comparison is enforced by refinement; monotonicity keeps the old ones.
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hNew d e he
    · exact (hOld d hd q hq).imp (fun h ↦ e.monotone_pullback h) (fun h ↦ e.monotone_pullback h)

/-- The transformed exponents of any finite family form a
coordinatewise chain on each chart of a finite cover of the closed cube. -/
lemma exists_cover_ordering_exponents {ι : Type*} [Fintype ι]
    (exponents : Finset (ι → ℝ)) :
    ∃ charts : Finset (MonomialCubeChart ι), MonomialCubeChart.Covers charts ∧
      ∀ c ∈ charts, ∀ u ∈ exponents, ∀ v ∈ exponents,
        c.pullback u ≤ c.pullback v ∨ c.pullback v ≤ c.pullback u := by
  -- Apply the pair refinement to the full Cartesian square of the finite family.
  obtain ⟨charts, hCover, hOrder⟩ := exists_cover_ordering_pairs (exponents ×ˢ exponents)
  exact ⟨charts, hCover, fun c hc u hu v hv ↦ hOrder c hc (u, v) (Finset.mem_product.mpr ⟨hu, hv⟩)⟩

/-- A finite coinitial subset of a support supplies a least
transformed exponent once the chart has ordered that finite subset. -/
lemma exists_least_pullback {ι : Type*} [Fintype ι]
    (chart : MonomialCubeChart ι) {support : Set (ι → ℝ)} (hSupport : support.Nonempty)
    {minima : Finset (ι → ℝ)} (hSub : (minima : Set (ι → ℝ)) ⊆ support)
    (hCoinitial : ∀ exponent ∈ support, ∃ m ∈ minima, m ≤ exponent)
    (hOrder : ∀ u ∈ minima, ∀ v ∈ minima,
      chart.pullback u ≤ chart.pullback v ∨ chart.pullback v ≤ chart.pullback u) :
    ∃ leading ∈ minima, IsLeast (chart.pullback '' support) (chart.pullback leading) := by
  have hMinima : (minima : Set (ι → ℝ)).Nonempty := by
    obtain ⟨a, ha⟩ := hSupport
    obtain ⟨m, hm, _⟩ := hCoinitial a ha
    exact ⟨m, hm⟩
  -- The finite transformed family has a minimal element, which is least by comparability.
  obtain ⟨_, hMinimal⟩ := (minima.finite_toSet.image chart.pullback).isPWO.exists_minimal
    (hMinima.image chart.pullback)
  obtain ⟨leading, hLeading, rfl⟩ := hMinimal.1
  refine ⟨leading, hLeading, ⟨⟨leading, hSub hLeading, rfl⟩, ?_⟩⟩
  rintro _ ⟨exponent, hExponent, rfl⟩
  obtain ⟨m, hm, hLe⟩ := hCoinitial exponent hExponent
  rcases hOrder leading hLeading m hm with h | h
  · exact h.trans (chart.monotone_pullback hLe)
  · exact (hMinimal.2 ⟨m, hm, rfl⟩ h).trans (chart.monotone_pullback hLe)

/-- Coordinatewise well-founded supports stay
well-founded under a monomial chart's exponent pullback. -/
lemma isWF_pullback_coordinate {ι index : Type*} [Fintype ι]
    (chart : MonomialCubeChart ι) (exponent : index → ι → ℝ)
    (hSupport : ∀ k, (Set.range fun n ↦ exponent n k).IsWF) (i : ι) :
    (Set.range fun n ↦ chart.pullback (exponent n) i).IsWF := by
  -- A monotone scalar coordinate sends the partially well-ordered product to a
  -- well-founded set containing all realized exponents.
  have hProduct := Set.IsPWO.pi fun k ↦ (hSupport k).isPWO
  have hMono : Monotone (fun e : ι → ℝ ↦ chart.pullback e i) :=
    fun _ _ h ↦ chart.monotone_pullback h i
  refine (hProduct.image_of_monotone hMono).isWF.mono ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨exponent n, Set.mem_pi.mpr fun k _ ↦ ⟨n, rfl⟩, rfl⟩

end MonomialCubeChart
