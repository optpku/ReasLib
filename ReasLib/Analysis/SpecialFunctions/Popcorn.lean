/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.GDelta.MetrizableSpace
public import ReasLib.Analysis.SpecialFunctions.Dirichlet

/-!
# The popcorn function

`Real.popcorn` takes a rational real number to the reciprocal of its reduced
denominator and takes irrational numbers to zero. On `(0, 1)`, it is continuous
at irrational points because only finitely many rationals have denominator
below any fixed bound. Irrational points approaching a rational point witness
discontinuity there.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Section 3.2.
-/

public section
open Filter
open scoped Topology Rat

namespace Real

private lemma irrational_seq_at_rational {c : ℝ}
    (hc : ∃ q : ℚ, (q : ℝ) = c) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 c) ∧ ∀ n, Irrational (u n) := by
  classical
  obtain ⟨_, _⟩ := hc
  let ε : ℕ → ℝ := fun n => (1 : ℝ) / (n.succ : ℝ)
  have ε_pos : ∀ n, 0 < ε n := fun n => by
    have : 0 < (n.succ : ℝ) := by exact_mod_cast Nat.succ_pos n
    simpa [ε] using one_div_pos.2 this
  have bound : ∀ n, c - ε n < c + ε n := fun n => by
    have hpos := ε_pos n
    exact (sub_lt_self c hpos).trans (lt_add_of_pos_right c hpos)
  have irr_seq :
      ∀ n, ∃ r, Irrational r ∧ c - ε n < r ∧ r < c + ε n := fun n =>
    exists_irrational_btwn (bound n)
  classical
  choose u hu using irr_seq
  have hu_dist (n : ℕ) : dist (u n) c < ε n := by
    have hleft : -(ε n) < u n - c := by
      simpa [sub_eq_add_neg] using add_lt_add_left (hu n).2.1 (-c)
    have hright : u n - c < ε n := by
      simpa [sub_eq_add_neg] using add_lt_add_left (hu n).2.2 (-c)
    simpa [dist_eq_norm, Real.norm_eq_abs] using abs_lt.2 ⟨hleft, hright⟩
  have hu_nonneg : ∀ n, 0 ≤ dist (u n) c := fun _ => dist_nonneg
  have hu_bound : ∀ n, dist (u n) c ≤ ε n := fun n => (hu_dist n).le
  have hε_lim :
      Tendsto (fun n : ℕ => ε n) atTop (𝓝 (0 : ℝ)) := by
    simpa [ε, Nat.cast_succ, add_comm, add_left_comm, add_assoc] using
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hdist_lim :
      Tendsto (fun n => dist (u n) c) atTop (𝓝 (0 : ℝ)) :=
    Filter.Tendsto.squeeze tendsto_const_nhds hε_lim hu_nonneg hu_bound
  refine ⟨u, ?_, ?_⟩
  · simpa [tendsto_iff_dist_tendsto_zero] using hdist_lim
  · intro n
    exact (hu n).1

/-- The Thomae (popcorn) function assigns the reciprocal of the reduced
denominator to a rational real and assigns zero to an irrational real. On the
open unit interval it is continuous at irrational points and discontinuous at
rational points. -/
noncomputable def popcorn (x : ℝ) : ℝ :=
  by
    classical
    refine if hx : ∃ q : ℚ, (q : ℝ) = x then ?pos else 0
    exact ((Classical.choose hx).den : ℝ)⁻¹

/-- On a rational input, the popcorn value is the reciprocal of its reduced denominator. -/
lemma popcorn_value_rational (q : ℚ) :
    popcorn (q : ℝ) = (q.den : ℝ)⁻¹ := by
  classical
  have hx : ∃ r : ℚ, (r : ℝ) = (q : ℝ) := ⟨q, rfl⟩
  have hchoose : Classical.choose hx = q := by
    apply Rat.cast_injective (α := ℝ)
    exact Classical.choose_spec hx
  calc
    popcorn (q : ℝ)
        = ((Classical.choose hx).den : ℝ)⁻¹ := by
          simp [popcorn]
    _ = (q.den : ℝ)⁻¹ := by
          simp

/-- The popcorn function vanishes at irrational inputs. -/
lemma popcorn_value_irrational {x : ℝ} (hx : Irrational x) :
    popcorn x = 0 := by
  classical
  have hx' : ¬ ∃ q : ℚ, (q : ℝ) = x := by
    simpa [Irrational] using hx
  simp [popcorn, hx']

/-- Rationals in the unit interval with bounded denominator form a finite set. -/
lemma finite_rat_interval_small_denom (K : ℕ) :
    {q : ℚ | q ∈ Set.Icc (0 : ℚ) 1 ∧ q.den ≤ K}.Finite := by
  classical
  let S : Set ℚ :=
    {q : ℚ | q ∈ Set.Icc (0 : ℚ) 1 ∧ q.den ≤ K}
  let D := Finset.Icc 1 K
  let M := Finset.range (K + 1)
  let T :
      Finset ℚ :=
    (D.product M).image fun p : ℕ × ℕ => (p.2 : ℚ) / (p.1 : ℚ)
  have hsubset :
      S ⊆ (T : Set ℚ) := by
    intro q hq
    rcases hq with ⟨hqIcc, hden_le⟩
    have hden_pos : 1 ≤ q.den := Nat.succ_le_of_lt (Rat.den_pos q)
    have hden_mem : q.den ∈ D := Finset.mem_Icc.mpr ⟨hden_pos, hden_le⟩
    have hq0 : 0 ≤ q := hqIcc.1
    have hq1 : q ≤ 1 := hqIcc.2
    have hnum_nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
    set m : ℕ := q.num.toNat
    have hm_int : (m : ℤ) = q.num :=
      Int.toNat_of_nonneg hnum_nonneg
    have hx_divInt := q.num_divInt_den
    have hx_mInt : ((m : ℤ) /. q.den) = q := by
      convert hx_divInt using 1
      · simp [hm_int]
    have hx_cast :
        ((m : ℚ) / q.den) = ((m : ℤ) /. q.den) := by
      simpa using (Rat.natCast_div_eq_divInt m q.den)
    have hq_eq' :
        ((m : ℚ) / q.den) = q := by
      simpa [hx_cast] using hx_mInt
    have hq_eq : q = (m : ℚ) / q.den := hq_eq'.symm
    have hm_le_den : m ≤ q.den := by
      have hfrac_le : (m : ℚ) / q.den ≤ (1 : ℚ) := by
        have := hq_eq ▸ hq1
        simpa using this
      have hden_pos' :
          (0 : ℚ) < q.den := by
        exact_mod_cast (Rat.den_pos q)
      have hm_le_rat :
          (m : ℚ) ≤ q.den := by
        have := (div_le_iff₀ hden_pos').mp hfrac_le
        simpa using this
      have hm_le_int :
          (m : ℤ) ≤ (q.den : ℤ) := by
        exact_mod_cast hm_le_rat
      exact_mod_cast hm_le_int
    have hm_le_K : m ≤ K := hm_le_den.trans hden_le
    have hm_mem : m ∈ M := by
      have : m < K + 1 := Nat.lt_succ_of_le hm_le_K
      simpa [M, Finset.mem_range] using this
    have : q ∈ T := by
      refine Finset.mem_image.mpr ?_
      refine ⟨⟨q.den, m⟩, ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨hden_mem, hm_mem⟩
      · simpa using hq_eq'
    exact this
  have hSfinite : S.Finite :=
    (T.finite_toSet.subset hsubset)
  simpa [S] using hSfinite

/-- Real rational points in the unit interval with bounded denominator form a finite set. -/
lemma finite_small_denom_rationals (K : ℕ) :
    {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ q : ℚ, (q : ℝ) = x ∧ q.den ≤ K}.Finite := by
  classical
  let S : Set ℚ :=
    {q : ℚ | q ∈ Set.Icc (0 : ℚ) 1 ∧ q.den ≤ K}
  have hSfinite : S.Finite := by
    simpa [S] using finite_rat_interval_small_denom K
  have hset :
      {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
          ∃ q : ℚ, (q : ℝ) = x ∧ q.den ≤ K} =
        (fun q : ℚ => (q : ℝ)) '' S := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨hxIcc, q, hqx, hden⟩
      have hx0' : ((0 : ℚ) : ℝ) ≤ (q : ℝ) := by
        simpa [hqx.symm] using hxIcc.1
      have hx1' : (q : ℝ) ≤ ((1 : ℚ) : ℝ) := by
        simpa [hqx.symm] using hxIcc.2
      have hq_nonneg : 0 ≤ q := by
        simpa using (Rat.cast_le (K := ℝ)).1 hx0'
      have hq_le_one : q ≤ 1 := by
        simpa using (Rat.cast_le (K := ℝ)).1 hx1'
      have hqIcc : q ∈ Set.Icc (0 : ℚ) 1 := ⟨hq_nonneg, hq_le_one⟩
      refine ⟨q, ⟨hqIcc, hden⟩, ?_⟩
      exact hqx
    · intro hx
      rcases hx with ⟨q, hqS, hx⟩
      rcases hqS with ⟨hqIcc, hden⟩
      have hxIcc :
          (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        have hx0 : 0 ≤ (q : ℝ) := by
          exact_mod_cast hqIcc.1
        have hx1 : (q : ℝ) ≤ 1 := by
          exact_mod_cast hqIcc.2
        exact ⟨hx0, hx1⟩
      have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := by
        convert hxIcc using 1
        simp [hx]
      refine ⟨hx_mem, ⟨q, hx, hden⟩⟩
  have himage :
      ((fun q : ℚ => (q : ℝ)) '' S).Finite :=
    hSfinite.image _
  exact hset ▸ himage

/-- The popcorn function is discontinuous at every rational point of the open unit interval. -/
lemma popcorn_discontinuous_at_rational {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hc : ∃ q : ℚ, (q : ℝ) = c) : ¬ ContinuousAt popcorn c := by
  classical
  intro hcont
  have hc_between : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨hc0, hc1⟩
  obtain ⟨q, hq⟩ := hc
  obtain ⟨u, hu_tend, hu_irr⟩ :=
    irrational_seq_at_rational (c := c) ⟨q, hq⟩
  have hconst : ∀ n, popcorn (u n) = 0 := by
    intro n
    have hirr : Irrational (u n) := hu_irr n
    simpa using popcorn_value_irrational hirr
  have hcomp := hcont.tendsto.comp hu_tend
  have hlim_zero :
      Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (popcorn c)) := by
    convert hcomp using 1
    · funext n
      simp [Function.comp, hconst]
  have hval : popcorn c = (q.den : ℝ)⁻¹ := by
    have h := popcorn_value_rational q
    simp [hq] at h
    exact h
  have hpos : 0 < popcorn c := by
    have hden_pos : 0 < (q.den : ℝ) := by
      exact_mod_cast (Rat.den_pos q)
    simpa [hval] using inv_pos.mpr hden_pos
  have hzero :
      (0 : ℝ) = popcorn c :=
    tendsto_nhds_unique (f := fun _ : ℕ => (0 : ℝ))
      tendsto_const_nhds hlim_zero
  have : popcorn c = 0 := hzero.symm
  exact hpos.ne' this

/-- The popcorn function is continuous at every irrational point of the open unit interval. -/
lemma popcorn_continuous_at_irrational {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hc : Irrational c) : ContinuousAt popcorn c := by
  classical
  have hpc : popcorn c = 0 := popcorn_value_irrational hc
  refine Metric.continuousAt_iff.2 ?_
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  let K := N + 1
  have hKpos_nat : 0 < K := Nat.succ_pos _
  have hK_inv_lt : (1 / (K : ℝ)) < ε := by
    simpa [K] using hN
  have hF_fin :
      {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
        ∃ q : ℚ, (q : ℝ) = x ∧ q.den ≤ K}.Finite :=
    finite_small_denom_rationals K
  have hc_not_mem : c ∉ {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ q : ℚ, (q : ℝ) = x ∧ q.den ≤ K} := by
    intro hmem
    rcases hmem with ⟨-, ⟨q, hq, -⟩⟩
    have : ¬ ∃ q : ℚ, (q : ℝ) = c := by
      simpa [Irrational] using hc
    exact this ⟨q, by simpa using hq⟩
  have hFclosed :
      IsClosed {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
        ∃ q : ℚ, (q : ℝ) = x ∧ q.den ≤ K} :=
    hF_fin.isClosed
  have hcompl_open :
      IsOpen ({x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
        ∃ q : ℚ, (q : ℝ) = x ∧ q.den ≤ K}ᶜ) :=
    hFclosed.isOpen_compl
  have hc_mem :
      c ∈ ({x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
        ∃ q : ℚ, (q : ℝ) = x ∧ q.den ≤ K}ᶜ) := by
    simpa using hc_not_mem
  obtain ⟨δ1, hδ1_pos, hδ1_subset⟩ :=
    Metric.mem_nhds_iff.1 (hcompl_open.mem_nhds hc_mem)
  let δ0 := min c (1 - c)
  have hδ0_pos :
      0 < δ0 :=
    (lt_min_iff).2 ⟨hc0, sub_pos.2 hc1⟩
  let δ := min δ0 δ1
  have hδ_pos :
      0 < δ :=
    (lt_min_iff).2 ⟨hδ0_pos, hδ1_pos⟩
  refine ⟨δ, hδ_pos, ?_⟩
  intro x hx
  have hxabs : |x - c| < δ := by
    simpa [Real.dist_eq, abs_sub_comm] using hx
  have hxδ0 :
      |x - c| < δ0 :=
    lt_of_lt_of_le hxabs (min_le_left _ _)
  have hxδ1 :
      |x - c| < δ1 :=
    lt_of_lt_of_le hxabs (min_le_right _ _)
  have hx_bounds := abs_lt.1 hxδ0
  have hx_lower :
      c - δ0 < x := by
    have h := hx_bounds.1
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
      using add_lt_add_right h c
  have hx_upper :
      x < c + δ0 := by
    have h := hx_bounds.2
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
      using add_lt_add_right h c
  have hδ0_le_c : δ0 ≤ c := min_le_left _ _
  have hδ0_le_one : δ0 ≤ 1 - c := min_le_right _ _
  have hx_pos : 0 < x := by
    have hnonneg : 0 ≤ c - δ0 := sub_nonneg.mpr hδ0_le_c
    exact lt_of_le_of_lt hnonneg hx_lower
  have hx_lt_one : x < 1 := by
    have hsum_le :
        c + δ0 ≤ 1 := by
      have := add_le_add_left hδ0_le_one c
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
    exact lt_of_lt_of_le hx_upper hsum_le
  have hxIcc :
      x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx_pos.le, hx_lt_one.le⟩
  have hx_not_mem :
      x ∉ {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
        ∃ q : ℚ, (q : ℝ) = x ∧ q.den ≤ K} := by
    have hx_ball :
        x ∈ Metric.ball c δ1 := by
      simpa [Real.dist_eq, abs_sub_comm] using hxδ1
    have : x ∈
        ({x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
            ∃ q : ℚ, (q : ℝ) = x ∧ q.den ≤ K}ᶜ) :=
      hδ1_subset hx_ball
    exact this
  by_cases hx_rat : ∃ q : ℚ, (q : ℝ) = x
  · rcases hx_rat with ⟨q, hqx⟩
    have hden_gt : K < q.den := by
      have hden_not_le :
          ¬ q.den ≤ K := by
        intro hle
        have : x ∈
            {x : ℝ |
              x ∈ Set.Icc (0 : ℝ) 1 ∧
                ∃ q' : ℚ, (q' : ℝ) = x ∧ q'.den ≤ K} := by
          refine ⟨hxIcc, ?_⟩
          exact ⟨q, hqx, hle⟩
        exact hx_not_mem this
      exact Nat.lt_of_not_ge hden_not_le
    have hpop_val :
        popcorn x = (q.den : ℝ)⁻¹ := by
      have h := popcorn_value_rational q
      simp [hqx] at h
      exact h
    have hden_pos : 0 < (q.den : ℝ) := by
      exact_mod_cast (Rat.den_pos q)
    have hKpos : 0 < (K : ℝ) :=
      by exact_mod_cast hKpos_nat
    have hden_gt' : (K : ℝ) < (q.den : ℝ) := by
      exact_mod_cast hden_gt
    have hrecip_lt :
        (q.den : ℝ)⁻¹ < (K : ℝ)⁻¹ := by
      have := (one_div_lt_one_div_of_lt hKpos) hden_gt'
      simpa [one_div] using this
    have hpop_lt :
        popcorn x < (1 / (K : ℝ)) := by
      simpa [hpop_val] using hrecip_lt
    have hnonneg :
        0 ≤ popcorn x := by
      have hpos :
          0 < popcorn x := by
        simpa [hpop_val] using inv_pos.mpr hden_pos
      exact hpos.le
    have hpop_abs :
        |popcorn x| = popcorn x := by
      simp [abs_of_nonneg hnonneg]
    have hx_bound :
        |popcorn x| < ε := by
      simpa [hpop_abs] using lt_trans hpop_lt hK_inv_lt
    simpa [Real.dist_eq, hpc] using hx_bound
  · have hx_irr : Irrational x := by
      simpa [Irrational] using hx_rat
    have hzero :
        popcorn x = 0 :=
      popcorn_value_irrational hx_irr
    have hx_bound :
        |popcorn x| < ε := by
      simpa [hzero] using hε
    simpa [Real.dist_eq, hpc, hzero] using hx_bound

end Real
