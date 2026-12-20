/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variation of an integral primitive

For a locally integrable real function, the variation of its primitive based at
zero on a compact interval in the nonnegative half-line equals the integral of
its absolute value on that interval. The module first bounds the extended
variation using increments of the primitive, then proves absolute continuity
of the cumulative variation and obtains the reverse bound by differentiation.
-/

public section

open MeasureTheory Set
open scoped ENNReal

/-- For a locally volume-integrable real function, the extended variation of its primitive
based at zero on `[x, y]` with `0 ≤ x ≤ y` is bounded by the integral of its absolute value
on that interval, converted to an extended nonnegative real. -/
theorem intervalIntegral.eVariationOn_primitive_le_integral_abs {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    eVariationOn (fun z : ℝ ↦ ∫ s in (0 : ℝ)..z, f s) (Set.Icc x y) ≤
      ENNReal.ofReal (∫ s in x..y, |f s|) := by
  let F : ℝ → ℝ := fun z ↦ ∫ s in (0 : ℝ)..z, f s
  let H : ℝ → ℝ := fun z ↦ ∫ s in (0 : ℝ)..z, |f s|
  -- Rewrite primitive increments on nonnegative intervals as interval integrals.
  have hIncrement {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      F b - F a = ∫ s in a..b, f s := by
    have h0a : IntervalIntegrable f volume (0 : ℝ) a :=
      (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    have habInt : IntervalIntegrable f volume a b :=
      (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    have hadd : F a + ∫ s in a..b, f s = F b := by
      simpa [F] using intervalIntegral.integral_add_adjacent_intervals h0a habInt
    linarith
  have hAbsIncrement {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      H b - H a = ∫ s in a..b, |f s| := by
    have h0a : IntervalIntegrable (fun s ↦ |f s|) volume (0 : ℝ) a :=
      ((hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable).abs
    have habInt : IntervalIntegrable (fun s ↦ |f s|) volume a b :=
      ((hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable).abs
    have hadd : H a + ∫ s in a..b, |f s| = H b := by
      simpa [H] using intervalIntegral.integral_add_adjacent_intervals h0a habInt
    linarith
  -- The primitive of `|f|` is monotone on `[x, y]`.
  have hH_mono : MonotoneOn H (Set.Icc x y) := by
    intro a ha b hb hab
    have ha0 : 0 ≤ a := hx.trans ha.1
    have hnonneg : 0 ≤ ∫ s in a..b, |f s| := by
      exact intervalIntegral.integral_nonneg hab fun _ _ => abs_nonneg _
    have : 0 ≤ H b - H a := by
      rw [hAbsIncrement ha0 hab]
      exact hnonneg
    linarith
  -- Compare every partition increment with the corresponding increment of `H`, then telescope.
  apply iSup_le
  rintro ⟨n, ⟨u, hu, us⟩⟩
  calc
    ∑ i ∈ Finset.range n, edist (F (u (i + 1))) (F (u i)) =
        ∑ i ∈ Finset.range n, ENNReal.ofReal |∫ s in u i..u (i + 1), f s| := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have h0ui : 0 ≤ u i := hx.trans (us i).1
      have hui : u i ≤ u (i + 1) := hu (Nat.le_succ _)
      rw [edist_dist, Real.dist_eq]
      congr 1
      rw [hIncrement h0ui hui]
    _ ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (H (u (i + 1)) - H (u i)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h0ui : 0 ≤ u i := hx.trans (us i).1
      have hui : u i ≤ u (i + 1) := hu (Nat.le_succ _)
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        |∫ s in u i..u (i + 1), f s| ≤ ∫ s in u i..u (i + 1), |f s| :=
          intervalIntegral.abs_integral_le_integral_abs hui
        _ = H (u (i + 1)) - H (u i) := by rw [hAbsIncrement h0ui hui]
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (H (u (i + 1)) - H (u i))) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro i hi
      exact sub_nonneg_of_le (hH_mono (us i) (us (i + 1)) (hu (Nat.le_succ _)))
    _ = ENNReal.ofReal (H (u n) - H (u 0)) := by
      rw [Finset.sum_range_sub fun i => H (u i)]
    _ ≤ ENNReal.ofReal (H y - H x) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have hun : u n ∈ Set.Icc x y := us n
      have hu0 : u 0 ∈ Set.Icc x y := us 0
      exact sub_le_sub
        (hH_mono hun (by simpa using show y ∈ Set.Icc x y by exact ⟨hxy, le_rfl⟩) hun.2)
        (hH_mono (by simpa using show x ∈ Set.Icc x y by exact ⟨le_rfl, hxy⟩) hu0 hu0.1)
    _ = ENNReal.ofReal (∫ s in x..y, |f s|) := by
      rw [hAbsIncrement hx hxy]

/-- For a locally volume-integrable real function, the variation increment of its primitive
based at zero on `[x, y]` with `0 ≤ x ≤ y` is bounded by the integral of its absolute value
on that interval. -/
theorem intervalIntegral.variationOnFromTo_primitive_le_integral_abs {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    variationOnFromTo (fun z : ℝ ↦ ∫ s in (0 : ℝ)..z, f s) univ x y ≤
      ∫ s in x..y, |f s| := by
  have hnonneg : 0 ≤ ∫ s in x..y, |f s| := by
    exact intervalIntegral.integral_nonneg hxy fun _ _ => abs_nonneg _
  -- Rewrite the signed variation to total variation and convert the `ENNReal` bound to `ℝ`.
  rw [variationOnFromTo.eq_of_le _ _ hxy, Set.univ_inter]
  calc
    (eVariationOn (fun z : ℝ ↦ ∫ s in (0 : ℝ)..z, f s) (Set.Icc x y)).toReal ≤
        (ENNReal.ofReal (∫ s in x..y, |f s|)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (intervalIntegral.eVariationOn_primitive_le_integral_abs hf hx hxy)
    _ = ∫ s in x..y, |f s| := by
      simp [hnonneg]

/-- For a locally volume-integrable real function, the first variation of its primitive
based at zero is absolutely continuous on every interval `[0, t]` with `0 ≤ t`. -/
theorem intervalIntegral.absolutelyContinuous_variationOnFromTo_primitive {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) {t : ℝ} (ht : 0 ≤ t) :
    AbsolutelyContinuousOnInterval
      (variationOnFromTo (fun z : ℝ ↦ ∫ s in (0 : ℝ)..z, f s) univ 0) 0 t := by
  let s : Set ℝ := Set.Icc 0 t
  let F : ℝ → ℝ := fun z ↦ ∫ s in (0 : ℝ)..z, f s
  let V : ℝ → ℝ := variationOnFromTo F univ 0
  let H : ℝ → ℝ := fun z ↦ ∫ s in (0 : ℝ)..z, |f s|
  have hs0 : (0 : ℝ) ∈ s := by simp [s, ht]
  have hIntAbs : IntervalIntegrable (fun z ↦ |f z|) volume (0 : ℝ) t :=
    ((hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable).abs
  have hH_ac : AbsolutelyContinuousOnInterval H 0 t := by
    -- The primitive of `|f|` is absolutely continuous on `[0, t]`.
    simpa [H] using hIntAbs.absolutelyContinuousOnInterval_intervalIntegral (by simp [ht])
  have hH_increment {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
      H y - H x = ∫ z in x..y, |f z| := by
    have h0x : IntervalIntegrable (fun z ↦ |f z|) volume (0 : ℝ) x :=
      ((hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable).abs
    have hxyInt : IntervalIntegrable (fun z ↦ |f z|) volume x y :=
      ((hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable).abs
    have hadd : H x + ∫ z in x..y, |f z| = H y := by
      simpa [H] using intervalIntegral.integral_add_adjacent_intervals h0x hxyInt
    linarith
  -- The real primitive has finite variation on every subinterval of `[0, t]`.
  have hF_loc : LocallyBoundedVariationOn F s := by
    intro a b ha hb
    by_cases hab : a ≤ b
    · have hEq : s ∩ Set.Icc a b = Set.Icc a b := by
        ext z
        constructor
        · intro hz
          exact hz.2
        · intro hz
          exact ⟨⟨ha.1.trans hz.1, hz.2.trans hb.2⟩, hz⟩
      have hbound :
          eVariationOn F (s ∩ Set.Icc a b) ≤ ENNReal.ofReal (∫ z in a..b, |f z|) := by
        simpa [F, hEq] using intervalIntegral.eVariationOn_primitive_le_integral_abs hf ha.1 hab
      exact (hbound.trans_lt ENNReal.ofReal_lt_top).ne
    · have hsub : (s ∩ Set.Icc a b).Subsingleton :=
        (Set.subsingleton_Icc_of_ge (le_of_not_ge hab)).anti Set.inter_subset_right
      simp [BoundedVariationOn, eVariationOn.subsingleton F hsub]
  have hV_eq {x : ℝ} (hx : x ∈ s) : variationOnFromTo F s 0 x = V x := by
    -- Restricting the variation to `[0, t]` does not change it before time `x`.
    dsimp [V]
    rw [variationOnFromTo.eq_of_le _ _ hx.1, variationOnFromTo.eq_of_le _ _ hx.1, Set.univ_inter]
    have hSet : s ∩ Set.Icc 0 x = Set.Icc 0 x := by
      ext z
      constructor
      · intro hz
        exact hz.2
      · intro hz
        exact ⟨⟨hz.1, hz.2.trans hx.2⟩, hz⟩
    simp [hSet]
  have hV_diff {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y) :
      V y - V x = variationOnFromTo F univ x y := by
    -- The variation increment from `x` to `y` is the difference of the anchored variation path.
    calc
      V y - V x = variationOnFromTo F s 0 y - variationOnFromTo F s 0 x := by
        rw [hV_eq hy, hV_eq hx]
      _ = variationOnFromTo F s x y := by
        have hadd :=
          variationOnFromTo.add hF_loc (a := 0) (b := x) (c := y) hs0 hx hy
        linarith
      _ = variationOnFromTo F univ x y := by
        rw [variationOnFromTo.eq_of_le _ _ hxy, variationOnFromTo.eq_of_le _ _ hxy, Set.univ_inter]
        have hSet : s ∩ Set.Icc x y = Set.Icc x y := by
          ext z
          constructor
          · intro hz
            exact hz.2
          · intro hz
            exact ⟨⟨hx.1.trans hz.1, hz.2.trans hy.2⟩, hz⟩
        simp [hSet]
  have hV_le {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y) :
      V y - V x ≤ H y - H x := by
    rw [hV_diff hx hy hxy, hH_increment hx.1 hxy]
    simpa [F] using intervalIntegral.variationOnFromTo_primitive_le_integral_abs hf hx.1 hxy
  have hH_mono : MonotoneOn H s := by
    intro x hx y hy hxy
    have hnonneg : 0 ≤ ∫ z in x..y, |f z| := by
      exact intervalIntegral.integral_nonneg hxy fun _ _ => abs_nonneg _
    have : 0 ≤ H y - H x := by
      rw [hH_increment hx.1 hxy]
      exact hnonneg
    linarith
  have hM_mono : MonotoneOn (H - V) s := by
    -- The remainder `H - V` is increasing because every variation increment is bounded by `H`.
    intro x hx y hy hxy
    have hle := hV_le hx hy hxy
    change H x - V x ≤ H y - V y
    linarith
  have hM_dist {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
      dist ((H - V) x) ((H - V) y) ≤ dist (H x) (H y) := by
    rcases le_total x y with hxy | hyx
    · have hHxy : H x ≤ H y := hH_mono hx hy hxy
      have hMxy : (H - V) x ≤ (H - V) y := hM_mono hx hy hxy
      have hVnonneg : 0 ≤ V y - V x := by
        rw [hV_diff hx hy hxy]
        exact variationOnFromTo.nonneg_of_le _ _ hxy
      have : ((H - V) y - (H - V) x) ≤ H y - H x := by
        calc
          ((H - V) y - (H - V) x) = (H y - H x) - (V y - V x) := by
            simp [Pi.sub_apply]
            ring
          _ ≤ H y - H x := sub_le_self _ hVnonneg
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hMxy), Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr hHxy)]
      linarith only [this]
    · have hHxy : H y ≤ H x := hH_mono hy hx hyx
      have hMxy : (H - V) y ≤ (H - V) x := hM_mono hy hx hyx
      have hVnonneg : 0 ≤ V x - V y := by
        rw [hV_diff hy hx hyx]
        exact variationOnFromTo.nonneg_of_le _ _ hyx
      have : ((H - V) x - (H - V) y) ≤ H x - H y := by
        calc
          ((H - V) x - (H - V) y) = (H x - H y) - (V x - V y) := by
            simp [Pi.sub_apply]
            ring
          _ ≤ H x - H y := sub_le_self _ hVnonneg
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hMxy), Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr hHxy)]
      linarith only [this]
  have hM_ac : AbsolutelyContinuousOnInterval (H - V) 0 t := by
    -- Transfer the absolute continuity of `H` to `H - V` via the pointwise distance control.
    rw [absolutelyContinuousOnInterval_iff]
    intro ε hε
    rcases (absolutelyContinuousOnInterval_iff H 0 t).mp hH_ac ε hε with ⟨δ, hδ, hδH⟩
    refine ⟨δ, hδ, ?_⟩
    intro E hE hlen
    have hsum :
        ∑ i ∈ Finset.range E.1, dist ((H - V) (E.2 i).1) ((H - V) (E.2 i).2) ≤
          ∑ i ∈ Finset.range E.1, dist (H (E.2 i).1) (H (E.2 i).2) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hleft : (E.2 i).1 ∈ s := by
        simpa [s, uIcc_of_le ht] using (hE.1 i hi).1
      have hright : (E.2 i).2 ∈ s := by
        simpa [s, uIcc_of_le ht] using (hE.1 i hi).2
      exact hM_dist hleft hright
    exact lt_of_le_of_lt hsum (hδH E hE hlen)
  -- Subtract the absolutely continuous remainder from `H` to recover the variation path.
  have hV_ac : AbsolutelyContinuousOnInterval (H - (H - V)) 0 t := hH_ac.sub hM_ac
  convert hV_ac using 1
  funext x
  change V x = H x - (H x - V x)
  ring

/-- For a locally volume-integrable real function `f` and `0 ≤ t`, the first variation of
its interval-integral primitive based at zero equals the integral of `|f|` from `0` to `t`. -/
theorem intervalIntegral.variationOnFromTo_primitive_eq_integral_abs {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) {t : ℝ} (ht : 0 ≤ t) :
    variationOnFromTo (fun z : ℝ ↦ ∫ s in (0 : ℝ)..z, f s) univ 0 t =
      ∫ s in (0 : ℝ)..t, |f s| := by
  rcases eq_or_lt_of_le ht with hzero | htpos
  · subst t
    simp only [variationOnFromTo.self, intervalIntegral.integral_same]
  · let s : Set ℝ := Set.Icc 0 t
    let F : ℝ → ℝ := fun z ↦ ∫ u in (0 : ℝ)..z, f u
    let V : ℝ → ℝ := variationOnFromTo F univ 0
    let H : ℝ → ℝ := fun z ↦ ∫ u in (0 : ℝ)..z, |f u|
    have hs0 : (0 : ℝ) ∈ s := by simp [s, ht]
    have hInt : IntervalIntegrable f volume (0 : ℝ) t :=
      (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    have hIntAbs : IntervalIntegrable (fun z ↦ |f z|) volume (0 : ℝ) t := hInt.abs
    have hV_ac : AbsolutelyContinuousOnInterval V 0 t := by
      -- The variation path is absolutely continuous by comparison with the primitive of `|f|`.
      simpa [F, V] using intervalIntegral.absolutelyContinuous_variationOnFromTo_primitive hf ht
    have hH_increment {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
        H y - H x = ∫ z in x..y, |f z| := by
      have h0x : IntervalIntegrable (fun z ↦ |f z|) volume (0 : ℝ) x :=
        ((hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable).abs
      have hxyInt : IntervalIntegrable (fun z ↦ |f z|) volume x y :=
        ((hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable).abs
      have hadd : H x + ∫ z in x..y, |f z| = H y := by
        simpa [H] using intervalIntegral.integral_add_adjacent_intervals h0x hxyInt
      linarith
    have hF_loc : LocallyBoundedVariationOn F s := by
      -- The interval estimate makes the real primitive locally of bounded variation on `[0, t]`.
      intro a b ha hb
      by_cases hab : a ≤ b
      · have hEq : s ∩ Set.Icc a b = Set.Icc a b := by
          ext z
          constructor
          · intro hz
            exact hz.2
          · intro hz
            exact ⟨⟨ha.1.trans hz.1, hz.2.trans hb.2⟩, hz⟩
        have hbound :
            eVariationOn F (s ∩ Set.Icc a b) ≤ ENNReal.ofReal (∫ z in a..b, |f z|) := by
          simpa [F, hEq] using intervalIntegral.eVariationOn_primitive_le_integral_abs hf ha.1 hab
        exact (hbound.trans_lt ENNReal.ofReal_lt_top).ne
      · have hsub : (s ∩ Set.Icc a b).Subsingleton :=
          (Set.subsingleton_Icc_of_ge (le_of_not_ge hab)).anti Set.inter_subset_right
        simp [BoundedVariationOn, eVariationOn.subsingleton F hsub]
    have hV_eq {x : ℝ} (hx : x ∈ s) : variationOnFromTo F s 0 x = V x := by
      -- Restricting to `[0, t]` does not change the anchored variation before time `x`.
      dsimp [V]
      rw [variationOnFromTo.eq_of_le _ _ hx.1, variationOnFromTo.eq_of_le _ _ hx.1, Set.univ_inter]
      have hSet : s ∩ Set.Icc 0 x = Set.Icc 0 x := by
        ext z
        constructor
        · intro hz
          exact hz.2
        · intro hz
          exact ⟨⟨hz.1, hz.2.trans hx.2⟩, hz⟩
      simp [hSet]
    have hV_diff {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y) :
        V y - V x = variationOnFromTo F univ x y := by
      -- The increment of the variation path is the variation on the subinterval `[x, y]`.
      calc
        V y - V x = variationOnFromTo F s 0 y - variationOnFromTo F s 0 x := by
          rw [hV_eq hy, hV_eq hx]
        _ = variationOnFromTo F s x y := by
          have hadd :=
            variationOnFromTo.add hF_loc (a := 0) (b := x) (c := y) hs0 hx hy
          linarith
        _ = variationOnFromTo F univ x y := by
          rw [variationOnFromTo.eq_of_le _ _ hxy, variationOnFromTo.eq_of_le _ _ hxy, Set.univ_inter]
          have hSet : s ∩ Set.Icc x y = Set.Icc x y := by
            ext z
            constructor
            · intro hz
              exact hz.2
            · intro hz
              exact ⟨⟨hx.1.trans hz.1, hz.2.trans hy.2⟩, hz⟩
          simp [hSet]
    have hF_abs_le {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y) :
        |F y - F x| ≤ V y - V x := by
      simpa only [hV_eq hx, hV_eq hy] using
        variationOnFromTo.abs_sub_le_sub_of_le hF_loc hs0 hx hy hxy
    have hV_le {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y) :
        V y - V x ≤ H y - H x := by
      rw [hV_diff hx hy hxy, hH_increment hx.1 hxy]
      simpa [F] using intervalIntegral.variationOnFromTo_primitive_le_integral_abs hf hx.1 hxy
    have hV_sub_mono : MonotoneOn (V - F) s := by
      -- The functions `V - F` and `V + F` are increasing on `[0, t]`.
      intro x hx y hy hxy
      have habs := hF_abs_le hx hy hxy
      have hle : F y - F x ≤ V y - V x := (le_abs_self _).trans habs
      change V x - F x ≤ V y - F y
      linarith
    have hV_add_mono : MonotoneOn (V + F) s := by
      intro x hx y hy hxy
      have habs := hF_abs_le hx hy hxy
      have hle : -(F y - F x) ≤ V y - V x := (neg_le_abs _).trans habs
      change V x + F x ≤ V y + F y
      linarith
    have hHV_mono : MonotoneOn (H - V) s := by
      intro x hx y hy hxy
      have hle := hV_le hx hy hxy
      change H x - V x ≤ H y - V y
      linarith
    have hDeriv_eq :
        ∀ᵐ x, x ∈ s → deriv V x = |f x| := by
      -- Differentiate the three monotone functions on `[0, t]` and squeeze `deriv V`.
      filter_upwards [hV_ac.ae_differentiableAt, hInt.ae_hasDerivAt_integral,
        hIntAbs.ae_hasDerivAt_integral] with x hxV hxF hxH hxmem
      have hsx : x ∈ s := hxmem
      have hUd : UniqueDiffWithinAt ℝ s x := (uniqueDiffOn_Icc htpos x hsx)
      have hV_within : HasDerivWithinAt V (deriv V x) s x :=
        (hxV (by simpa [s, uIcc_of_le ht] using hsx)).hasDerivAt.hasDerivWithinAt
      have hF_at : HasDerivAt F (f x) x := by
        exact hxF (by simpa only [s, uIcc_of_le ht] using hsx) 0
          (by rw [uIcc_of_le ht]; exact hs0)
      have hH_at : HasDerivAt H (|f x|) x := by
        exact hxH (by simpa only [s, uIcc_of_le ht] using hsx) 0
          (by rw [uIcc_of_le ht]; exact hs0)
      have hSub_nonneg : 0 ≤ deriv V x - f x := by
        have hmono := hV_sub_mono.derivWithin_nonneg (x := x)
        have hder :
            derivWithin (V - F) s x = deriv V x - f x := by
          exact (hV_within.sub hF_at.hasDerivWithinAt).derivWithin hUd
        simpa [hder] using hmono
      have hAdd_nonneg : 0 ≤ deriv V x + f x := by
        have hmono := hV_add_mono.derivWithin_nonneg (x := x)
        have hder :
            derivWithin (V + F) s x = deriv V x + f x := by
          exact (hV_within.add hF_at.hasDerivWithinAt).derivWithin hUd
        simpa [hder] using hmono
      have hTop_nonneg : 0 ≤ |f x| - deriv V x := by
        have hmono := hHV_mono.derivWithin_nonneg (x := x)
        have hder :
            derivWithin (H - V) s x = |f x| - deriv V x := by
          exact (hH_at.hasDerivWithinAt.sub hV_within).derivWithin hUd
        simpa [hder] using hmono
      have hAbs_le : |f x| ≤ deriv V x := by
        rw [abs_le]
        constructor <;> linarith
      have hTop_le : deriv V x ≤ |f x| := by
        linarith
      exact le_antisymm hTop_le hAbs_le
    have hIntegral_eq :
        ∫ x in (0 : ℝ)..t, deriv V x = ∫ x in (0 : ℝ)..t, |f x| := by
      -- Replace `deriv V` by `|f|` almost everywhere on the interval.
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hDeriv_eq] with x hx hxmem
      exact hx (by simpa [s, uIcc_of_le ht] using (uIoc_subset_uIcc hxmem))
    have hV_zero : V 0 = 0 := by
      -- The anchored variation path starts at zero.
      simpa [V] using variationOnFromTo.self F univ (0 : ℝ)
    calc
      V t = ∫ x in (0 : ℝ)..t, deriv V x := by
        simpa only [hV_zero, sub_zero] using hV_ac.integral_deriv_eq_sub.symm
      _ = ∫ x in (0 : ℝ)..t, |f x| := hIntegral_eq
