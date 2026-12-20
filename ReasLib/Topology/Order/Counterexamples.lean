/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Discontinuous increasing real functions

A bounded strictly increasing function on the unit interval can have infinitely many
discontinuities. The construction adds a floor-indexed partial sum of a geometric series to
the identity below 1, producing jumps at the points `1 - 1 / (k + 1)` as they approach 1.
The set of discontinuities on the interval is countable.

A second function makes an upward unit jump at zero. Its range is `(-∞, 0) ∪ [1, ∞)`,
and the inverse on that range is continuous.
-/

public section

open Filter
open BigOperators
open scoped BigOperators

namespace Real

/-- There exists a bounded strictly increasing real function on the unit interval that is discontinuous at every point of the sequence `1 - 1 / (k + 1)` and has countably many discontinuities there. -/
lemma exists_strictMonoOn_Icc_discontinuous_at_one_sub_inv_nat :
    ∃ f : ℝ → ℝ,
      StrictMonoOn f (Set.Icc 0 1) ∧
      BddBelow (f '' Set.Icc 0 1) ∧ BddAbove (f '' Set.Icc 0 1) ∧
      (∀ k : ℕ, ¬ ContinuousAt f (1 - (1 / (k.succ : ℝ)))) ∧
      Set.Countable {x : ℝ | x ∈ Set.Icc 0 1 ∧ ¬ ContinuousAt f x} := by
  classical
  -- Jump locations and helper partial sums.
  let c : ℕ → ℝ := fun k => 1 - (1 / (k.succ : ℝ))
  let g : ℝ → ℝ :=
    fun x =>
      Finset.sum (Finset.range (Nat.floor (1 / (1 - x)) + 1))
        (fun n => (1 / 2 : ℝ) ^ n)
  let f : ℝ → ℝ := fun x => if hx : x < 1 then x + g x else 3
  have hg_nonneg : ∀ x, 0 ≤ g x := by
    intro x
    refine Finset.sum_nonneg ?_
    intro n hn
    have : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    exact this
  have hg_mono_lt1 :
      ∀ {x y : ℝ}, x < 1 → y < 1 → x ≤ y → g x ≤ g y := by
    intro x y hx1 hy1 hxy
    have hposx : 0 < 1 - x := by linarith
    have hposy : 0 < 1 - y := by linarith
    have hdiv_le : 1 / (1 - x) ≤ 1 / (1 - y) :=
      one_div_le_one_div_of_le hposy (by linarith)
    have hfloor_le :
        Nat.floor (1 / (1 - x)) ≤ Nat.floor (1 / (1 - y)) :=
      Nat.floor_mono hdiv_le
    have hsubset :
        Finset.range (Nat.floor (1 / (1 - x)) + 1) ⊆
          Finset.range (Nat.floor (1 / (1 - y)) + 1) := by
      intro n hn
      exact Finset.mem_range.2
        (lt_of_lt_of_le (Finset.mem_range.1 hn) (Nat.succ_le_succ hfloor_le))
    refine Finset.sum_le_sum_of_subset_of_nonneg hsubset ?_
    intro n hn hn'
    have : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    exact this
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_iff_norm_lt_one).2 (by norm_num)
  have hgeom_tsum : tsum (fun n : ℕ => (1 / 2 : ℝ) ^ n) = (2 : ℝ) := by
    have hsum :
        tsum (fun n : ℕ => (1 / 2 : ℝ) ^ n) =
          (1 - (1 / 2 : ℝ))⁻¹ :=
      tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    calc
      tsum (fun n : ℕ => (1 / 2 : ℝ) ^ n) =
          (1 - (1 / 2 : ℝ))⁻¹ := hsum
      _ = (2 : ℝ) := by norm_num
  have hgeom_tsum_inv : tsum (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) = (2 : ℝ) := by
    simpa [one_div] using hgeom_tsum
  have hgeom_tsum_pow : tsum (fun n : ℕ => (2 ^ n : ℝ)⁻¹) = (2 : ℝ) := by
    simpa [one_div, inv_pow] using hgeom_tsum_inv
  have hg_le_two : ∀ x, g x ≤ 2 := by
    intro x
    have hnonneg : ∀ n : ℕ, 0 ≤ (1 / 2 : ℝ) ^ n := by
      intro n; positivity
    have hbound :=
      Summable.sum_le_tsum
        (s := Finset.range (Nat.floor (1 / (1 - x)) + 1))
        (f := fun n : ℕ => (1 / 2 : ℝ) ^ n)
        (by intro n hn; exact hnonneg n) hgeom
    have hbound' : Finset.sum (Finset.range (Nat.floor (1 / (1 - x)) + 1))
        (fun n : ℕ => (1 / 2 : ℝ) ^ n) ≤ (2 : ℝ) := by
      simpa [one_div, inv_pow, hgeom_tsum_pow] using hbound
    simpa [g] using hbound'
  have hstrict : StrictMonoOn f (Set.Icc 0 1) := by
    intro x hx y hy hxy
    have hxlt1 : x < 1 := lt_of_lt_of_le hxy hy.2
    by_cases hy1 : y < 1
    · have hylt1 : y < 1 := hy1
      have hgle : g x ≤ g y := hg_mono_lt1 hxlt1 hylt1 hxy.le
      have hxval : f x = x + g x := by simp [f, hxlt1]
      have hyval : f y = y + g y := by simp [f, hylt1]
      linarith
    · have hy1' : y = 1 := by linarith [hy.2, hy1]
      subst hy1'
      have hxval : f x = x + g x := by simp [f, hxlt1]
      have hyval : f (1 : ℝ) = 3 := by simp [f]
      have hgle : g x ≤ 2 := hg_le_two x
      have hx_lt3 : f x < 3 := by linarith
      linarith
  have hbddBelow : BddBelow (f '' Set.Icc 0 1) := by
    refine ⟨0, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    by_cases hxlt1 : x < 1
    · have hxval : f x = x + g x := by simp [f, hxlt1]
      have hx0 : 0 ≤ x := hx.1
      have hg0 : 0 ≤ g x := hg_nonneg x
      linarith
    · have hx1 : x = 1 := by linarith [hx.2, hxlt1]
      subst hx1
      simp [f]
  have hbddAbove : BddAbove (f '' Set.Icc 0 1) := by
    refine ⟨3, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    by_cases hxlt1 : x < 1
    · have hxval : f x = x + g x := by simp [f, hxlt1]
      have hgle : g x ≤ 2 := hg_le_two x
      linarith [hxval, hx.2, hgle]
    · have hx1 : x = 1 := by linarith [hx.2, hxlt1]
      subst hx1
      simp [f]
  have h_discont : ∀ k : ℕ, ¬ ContinuousAt f (c k) := by
    intro k
    set ck : ℝ := c k
    have hck_lt1 : ck < 1 := by
      have hkpos : 0 < (k.succ : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hpos : 0 < 1 / (k.succ : ℝ) := by
        have := inv_pos.mpr hkpos
        simpa using this
      linarith [hpos]
    have hfloor_ck : Nat.floor (1 / (1 - ck)) = k.succ := by
      have hden : 1 - ck = 1 / (k.succ : ℝ) := by
        simp [c, ck]
      have hval : 1 / (1 - ck) = (k.succ : ℝ) := by
        simp [hden]
      calc
        Nat.floor (1 / (1 - ck))
            = Nat.floor ((k + 1 : ℝ)) := by
              simp [hval, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
        _ = k + 1 := by
          simpa using (Nat.floor_natCast (k + 1))
    have hcont_hfun :
        ContinuousAt (fun x : ℝ => 1 / (1 - x)) ck := by
      have hneq : (1 - ck) ≠ 0 := by
        have hpos : 0 < 1 - ck := by linarith
        exact ne_of_gt hpos
      have hcont := (continuousAt_const.sub continuousAt_id).inv₀ hneq
      simpa [one_div, ck, c] using! hcont
    have hpowpos : 0 < (1 / 2 : ℝ) ^ k.succ := by positivity
    set ε : ℝ := (1 / 2 : ℝ) ^ k.succ / 2
    have hεpos : 0 < ε := by
      change 0 < (1 / 2 : ℝ) ^ k.succ / 2
      exact half_pos hpowpos
    intro hfcont
    rcases (Metric.continuousAt_iff.1 hfcont) ε hεpos with ⟨δ, hδpos, hδ⟩
    rcases (Metric.continuousAt_iff.1 hcont_hfun) (1 / 2) (by norm_num) with
      ⟨δ0, hδ0pos, hδ0⟩
    let δ' := min δ δ0
    have hδ'pos : 0 < δ' := lt_min hδpos hδ0pos
    let x : ℝ := ck - δ' / 2
    have hxlt_ck : x < ck := by
      have hpos : (0 : ℝ) < δ' / 2 := by linarith
      dsimp [x] at hpos ⊢
      linarith
    have hxlt1 : x < 1 := by linarith [hck_lt1, hxlt_ck]
    have hdist_x_ck : dist x ck = δ' / 2 := by
      have hxck : x - ck = -(δ' / 2) := by dsimp [x]; ring
      have hneg : x - ck < 0 := by linarith [hxck, hδ'pos]
      have hdist : dist x ck = |x - ck| := by simp [Real.dist_eq]
      have habs : |x - ck| = δ' / 2 := by
        have habs_neg : |x - ck| = -(x - ck) := abs_of_neg hneg
        have hxpos : -(x - ck) = δ' / 2 := by linarith [hxck]
        linarith
      linarith
    have hdist_lt_δ : dist x ck < δ := by
      have hδ'_le : δ' ≤ δ := min_le_left _ _
      linarith [hdist_x_ck, hδ'_le, hδpos]
    have hdist_lt_δ0 : dist x ck < δ0 := by
      have hδ'_le : δ' ≤ δ0 := min_le_right _ _
      linarith [hdist_x_ck, hδ'_le, hδ0pos]
    have hckinv : (1 - ck)⁻¹ = (k.succ : ℝ) := by
      have hden : 1 - ck = 1 / (k.succ : ℝ) := by simp [c, ck]
      simp [hden]
    have hclose :
        |1 / (1 - x) - (k.succ : ℝ)| < 1 / 2 := by
      have := hδ0 hdist_lt_δ0
      simpa [Real.dist_eq, hckinv] using this
    have hlt_succ : 1 / (1 - x) < (k.succ : ℝ) := by
      have hden_gt : 1 - ck < 1 - x := by linarith
      have hpos_ck : 0 < 1 - ck := by linarith
      have hckval : 1 / (1 - ck) = (k.succ : ℝ) := by
        have hden : 1 - ck = 1 / (k.succ : ℝ) := by simp [c, ck]
        simp [hden]
      have hxval : 1 / (1 - x) < 1 / (1 - ck) :=
        one_div_lt_one_div_of_lt hpos_ck hden_gt
      simpa [hckval] using hxval
    have hgt : (k : ℝ) < 1 / (1 - x) := by
      have hbounds := abs_lt.mp hclose
      have hneg : -(1 / 2) < 1 / (1 - x) - (k.succ : ℝ) := hbounds.1
      have hlow : (k.succ : ℝ) - 1 / 2 < 1 / (1 - x) := by linarith [hneg]
      have hklt : (k : ℝ) < (k.succ : ℝ) - 1 / 2 := by
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
        have hsucc : (k.succ : ℝ) = k + 1 := by norm_cast
        linarith
      exact lt_trans hklt hlow
    have hxpos : 0 ≤ 1 / (1 - x) := by
      have hpos : 0 < 1 - x := by linarith
      have hpos' : 0 < 1 / (1 - x) := by
        have hpos'' : 0 < (1 - x)⁻¹ := inv_pos.mpr hpos
        simpa [one_div] using hpos''
      exact hpos'.le
    have hfloor_x : Nat.floor (1 / (1 - x)) = k := by
      refine (Nat.floor_eq_iff hxpos).mpr ?_
      constructor
      · exact le_of_lt hgt
      · have hlt_succ' : 1 / (1 - x) < (k : ℝ) + 1 := by
          simpa [Nat.succ_eq_add_one] using hlt_succ
        exact hlt_succ'
    have hfloor_x_inv : Nat.floor ((1 - x)⁻¹) = k := by
      simpa [one_div] using hfloor_x
    have hxval : f x = x + g x := by simp [f, hxlt1]
    have hckval : f ck = ck + g ck := by simp [f, hck_lt1]
    have hgx :
        g x = Finset.sum (Finset.range k.succ) (fun n => (1 / 2 : ℝ) ^ n) := by
      dsimp [g]
      simp [hfloor_x_inv]
    have hgc :
        g ck =
          Finset.sum (Finset.range (k.succ + 1)) (fun n => (1 / 2 : ℝ) ^ n) := by
      dsimp [g]
      have hfloor_ck_inv : Nat.floor ((1 - ck)⁻¹) = k.succ := by
        simpa [one_div] using hfloor_ck
      simp [hfloor_ck_inv]
    have hsum :
        g ck - g x = (1 / 2 : ℝ) ^ k.succ := by
      have hsum' :=
        Finset.sum_range_succ (f := fun n => (1 / 2 : ℝ) ^ n) k.succ
      have hckg :
          g ck =
            Finset.sum (Finset.range k.succ) (fun n => (1 / 2 : ℝ) ^ n) +
              (1 / 2 : ℝ) ^ k.succ := by
        simpa [hgc] using hsum'
      have hxg :
          g x = Finset.sum (Finset.range k.succ) (fun n => (1 / 2 : ℝ) ^ n) := by
        simp [hgx]
      calc
        g ck - g x
            = (Finset.sum (Finset.range k.succ) (fun n => (1 / 2 : ℝ) ^ n) +
                (1 / 2 : ℝ) ^ k.succ) -
              Finset.sum (Finset.range k.succ) (fun n => (1 / 2 : ℝ) ^ n) := by
              linarith [hckg, hxg]
        _ = (1 / 2 : ℝ) ^ k.succ := by ring
    have hfx_lt : f x < f ck := by
      have hgle : g x ≤ g ck := by
        have hxle : x ≤ ck := by linarith
        exact hg_mono_lt1 hxlt1 hck_lt1 hxle
      linarith [hxval, hckval, hxlt_ck, hgle]
    have hdist_fx_ck : dist (f x) (f ck) = f ck - f x := by
      have hneg : f x - f ck < 0 := by linarith
      simp [Real.dist_eq, abs_of_neg hneg]
    have hdiff :
        f ck - f x = (ck - x) + (1 / 2 : ℝ) ^ k.succ := by
      linarith [hxval, hckval, hsum]
    have hdist_lower :
        (1 / 2 : ℝ) ^ k.succ ≤ dist (f x) (f ck) := by
      have hge : (1 / 2 : ℝ) ^ k.succ ≤ f ck - f x := by linarith
      linarith [hdist_fx_ck, hge]
    have hlt_eps : dist (f x) (f ck) < ε := by
      have hdist' : dist x ck < δ := hdist_lt_δ
      exact hδ hdist'
    have hε_le : ε ≤ (1 / 2 : ℝ) ^ k.succ := by
      change (1 / 2 : ℝ) ^ k.succ / 2 ≤ (1 / 2 : ℝ) ^ k.succ
      exact div_le_self (by positivity : 0 ≤ (1 / 2 : ℝ) ^ k.succ) (by norm_num : (1 : ℝ) ≤ 2)
    have hnot : ¬ dist (f x) (f ck) < ε := by
      have hge := le_trans hε_le hdist_lower
      linarith
    exact (hnot hlt_eps).elim
  have hfmono : Monotone f := by
    intro x y hxy
    by_cases hx1 : x < 1
    · by_cases hy1 : y < 1
      · have hgle : g x ≤ g y := hg_mono_lt1 hx1 hy1 hxy
        have hxval : f x = x + g x := by simp [f, hx1]
        have hyval : f y = y + g y := by simp [f, hy1]
        linarith
      · have hyge : (1 : ℝ) ≤ y := by linarith
        have hbound : f x ≤ 3 := by
          have hgle : g x ≤ 2 := hg_le_two x
          have hxval : f x = x + g x := by simp [f, hx1]
          have hxle : x ≤ 1 := le_of_lt hx1
          linarith [hxval, hgle, hxle]
        have : f y = 3 := by simp [f, hy1]
        linarith
    · have hxge : (1 : ℝ) ≤ x := le_of_not_gt hx1
      have hyge : (1 : ℝ) ≤ y := le_trans hxge hxy
      simp [f, hx1, (not_lt_of_ge hyge)]  -- both branches give `3`
  have hcountable :
      Set.Countable {x : ℝ | x ∈ Set.Icc 0 1 ∧ ¬ ContinuousAt f x} := by
    have hsubset :
        {x : ℝ | x ∈ Set.Icc 0 1 ∧ ¬ ContinuousAt f x} ⊆
          {x : ℝ | ¬ ContinuousAt f x} := by
      intro x hx
      exact hx.2
    have hcount := hfmono.countable_not_continuousAt
    exact hcount.mono hsubset
  refine ⟨f, hstrict, hbddBelow, hbddAbove, ?_, ?_⟩
  · intro k
    simpa [c] using h_discont k
  · exact hcountable

/-- The real function with an upward unit jump at zero is discontinuous there, has range `(-∞, 0) ∪ [1, ∞)`, and has a continuous explicit inverse on that range. -/
lemma jump_function_discontinuous_range_continuous_inverse :
    (let f : ℝ → ℝ := fun x => if x < 0 then x else x + 1
     let S : Set ℝ := {y : ℝ | y < 0 ∨ 1 ≤ y}
     let g : S → ℝ := fun y => if (y : ℝ) < 0 then (y : ℝ) else (y : ℝ) - 1
     ¬ ContinuousAt f 0 ∧ Set.image f Set.univ = S ∧ Continuous g) := by
  classical
  dsimp
  constructor
  · -- `f` is not continuous at `0` (jump from `0` to `1`)
    intro hf
    have h0 : (fun x : ℝ => if x < 0 then x else x + 1) 0 = 1 := by simp
    rcases (Metric.continuousAt_iff.1 hf) (1 / 2) (by norm_num) with ⟨δ, hδpos, hδ⟩
    let x : ℝ := -(δ / 2)
    have hxlt : x < 0 := by
      have hδpos' : 0 < δ / 2 := by linarith
      simpa [x] using hδpos'
    have hx_dist : dist x 0 < δ := by
      have hx : dist x 0 = δ / 2 := by
        have hδnonneg : 0 ≤ δ / 2 := by linarith
        calc
          dist x 0 = |x| := by simp
          _ = |δ / 2| := by simp [x]
          _ = δ / 2 := by simp [abs_of_nonneg hδnonneg]
      linarith
    have hfx : (fun x : ℝ => if x < 0 then x else x + 1) x = x := by
      simp [x, hxlt]
    have hdist_ge : (1 / 2 : ℝ) < dist x 1 := by
      have hxpos : (1 / 2 : ℝ) < 1 - x := by linarith
      have hxabs : |x - 1| = 1 - x := by
        have hx1 : x - 1 ≤ 0 := by linarith
        have hxabs' : |x - 1| = -(x - 1) := abs_of_nonpos hx1
        have hneg : -(x - 1) = 1 - x := by ring
        simpa [hneg] using hxabs'
      have hdist : dist x 1 = 1 - x := by
        simp [Real.dist_eq, hxabs]
      simpa [hdist] using hxpos
    have hcontra : dist x 1 < 1 / 2 := by
      have h := hδ hx_dist
      simpa [hfx] using h
    linarith
  · constructor
    · -- image of `f` is `(-∞, 0) ∪ [1, ∞)`
      ext y
      constructor
      · intro hy
        rcases hy with ⟨x, -, rfl⟩
        by_cases hx : x < 0
        · simp [hx]
        · have hx0 : 0 ≤ x := le_of_not_gt hx
          have h1 : 1 ≤ x + 1 := by linarith
          simp [hx, h1]
      · intro hy
        rcases hy with hyneg | hypos
        · refine ⟨y, by trivial, ?_⟩
          simp [hyneg]
        · refine ⟨y - 1, by trivial, ?_⟩
          have hx : ¬ y - 1 < 0 := by
            have hx0 : 0 ≤ y - 1 := by linarith
            exact not_lt.mpr hx0
          simp [hx, sub_add_cancel]
    · -- continuity of the explicit inverse `g`
      let h : ℝ → ℝ := fun x : ℝ => if x < 0 then x else x - 1
      have h_cont_neg : ∀ {y : ℝ}, y < 0 → ContinuousAt h y := by
        intro y hy
        have hIio : Set.Iio (0 : ℝ) ∈ nhds y :=
          IsOpen.mem_nhds isOpen_Iio hy
        have heq : h =ᶠ[nhds y] fun x => x := by
          refine Filter.eventually_of_mem hIio ?_
          intro x hx
          have hxlt : x < 0 := hx
          simp [h, hxlt]
        have hlim : Tendsto h (nhds y) (nhds y) :=
          (tendsto_congr' heq).2 tendsto_id
        have hyval : h y = y := by simp [h, hy]
        simpa [ContinuousAt, hyval] using hlim
      have h_cont_pos : ∀ {y : ℝ}, 0 < y → ContinuousAt h y := by
        intro y hy
        have hIoi : Set.Ioi (0 : ℝ) ∈ nhds y :=
          IsOpen.mem_nhds isOpen_Ioi hy
        have heq : h =ᶠ[nhds y] fun x => x - 1 := by
          refine Filter.eventually_of_mem hIoi ?_
          intro x hx
          have hx0 : ¬ x < 0 := not_lt.mpr (le_of_lt hx)
          simp [h, hx0]
        have hlin : ContinuousAt (fun x : ℝ => x - 1) y := by
          simpa [sub_eq_add_neg] using!
            (continuousAt_id.add (continuousAt_const : ContinuousAt (fun _ : ℝ => (-1 : ℝ)) y))
        have hlim : Tendsto h (nhds y) (nhds (y - 1)) :=
          (tendsto_congr' heq).2 hlin.tendsto
        have hyval : h y = y - 1 := by
          have hy0 : ¬ y < 0 := not_lt.mpr (le_of_lt hy)
          simp [h, hy0]
        simpa [ContinuousAt, hyval] using hlim
      have hcont : Continuous fun y : {y : ℝ | y < 0 ∨ 1 ≤ y} => h y := by
        refine continuous_iff_continuousAt.mpr ?_
        intro y
        rcases y.property with hyneg | hyge
        · have hycont : ContinuousAt h (y : ℝ) := h_cont_neg hyneg
          simpa [h] using! hycont.comp continuous_subtype_val.continuousAt
        · have hypos : 0 < (y : ℝ) := by linarith
          have hycont : ContinuousAt h (y : ℝ) := h_cont_pos hypos
          simpa [h] using! hycont.comp continuous_subtype_val.continuousAt
      simpa [h] using hcont

end Real
