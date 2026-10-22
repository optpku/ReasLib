module


public import Mathlib.Tactic
public import ReasLib.Analysis.SpecialFunctions.Inv
public import ReasLib.Analysis.SpecialFunctions.Pow
public import ReasLib.Analysis.SpecialFunctions.SinInv
public import ReasLib.Analysis.Polynomial.RealRoot
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open scoped Topology

section Chap03
section Section03

/-- Lemma 3.3.1. A continuous function `f : [a, b] → ℝ` is bounded. -/
lemma lemma_3_3_1 {a b : ℝ} (hle : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M := by
  simpa only [Real.norm_eq_abs] using isCompact_Icc.exists_bound_of_continuousOn hf

/-- Helper lemma for Theorem 3.3.2: a continuous function reaches its minimum on `[a, b]`. -/
lemma theorem_3_3_2_min_helper {a b : ℝ} (hle : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ c ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b, f c ≤ f x := by
  classical
  have hcompact : IsCompact (Set.Icc a b) := isCompact_Icc
  have hnonempty : (Set.Icc a b).Nonempty := ⟨a, ⟨le_rfl, hle⟩⟩
  obtain ⟨c, hc, hc_min⟩ := hcompact.exists_isMinOn hnonempty hf
  exact ⟨c, hc, by simpa [isMinOn_iff] using hc_min⟩

/-- Helper lemma for Theorem 3.3.2: a continuous function reaches its maximum on `[a, b]`. -/
lemma theorem_3_3_2_max_helper {a b : ℝ} (hle : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ d ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b, f x ≤ f d := by
  classical
  have hcompact : IsCompact (Set.Icc a b) := isCompact_Icc
  have hnonempty : (Set.Icc a b).Nonempty := ⟨a, ⟨le_rfl, hle⟩⟩
  obtain ⟨d, hd, hd_max⟩ := hcompact.exists_isMaxOn hnonempty hf
  exact ⟨d, hd, by simpa [isMaxOn_iff] using hd_max⟩

/-- Theorem 3.3.2 (Minimum-maximum theorem / Extreme value theorem). A continuous function
`f : [a, b] → ℝ` attains an absolute minimum and an absolute maximum on `[a, b]`. -/
theorem theorem_3_3_2 {a b : ℝ} (hle : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    (∃ c ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b, f c ≤ f x) ∧
      (∃ d ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b, f x ≤ f d) := by
  refine ⟨theorem_3_3_2_min_helper hle hf, theorem_3_3_2_max_helper hle hf⟩

private lemma example_3_3_3_sq_le_4 {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 2) : x ^ 2 ≤ 4 := by
  have hmul : (x - 2) * (x + 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) (by linarith [hx.1])
  have hsq : x ^ 2 - 4 ≤ 0 := by
    have hx_eq : (x - 2) * (x + 2) = x ^ 2 - 4 := by ring
    simpa [hx_eq] using hmul
  exact sub_nonpos.mp hsq

private lemma example_3_3_3_sq_le_100 {x : ℝ} (hx : x ∈ Set.Icc (-10 : ℝ) 10) : x ^ 2 ≤ 100 := by
  have hmul : (x - 10) * (x + 10) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) (by linarith [hx.1])
  have hsq : x ^ 2 - 100 ≤ 0 := by
    have hx_eq : (x - 10) * (x + 10) = x ^ 2 - 100 := by ring
    simpa [hx_eq] using hmul
  exact sub_nonpos.mp hsq

/-- Example 3.3.3. For `f x = x ^ 2 + 1` on `[-1, 2]`, the minimum is achieved at `x = 0`
with value `f 0 = 1` and the maximum at `x = 2` with value `f 2 = 5`. On the larger interval
`[-10, 10]`, the maximum occurs at the endpoints `x = 10` or `x = -10`. -/
lemma example_3_3_3 :
    (∀ x ∈ Set.Icc (-1 : ℝ) 2,
        (fun x : ℝ => x ^ 2 + 1) 0 ≤ (fun x : ℝ => x ^ 2 + 1) x) ∧
      (fun x : ℝ => x ^ 2 + 1) 0 = 1 ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 2,
        (fun x : ℝ => x ^ 2 + 1) x ≤ (fun x : ℝ => x ^ 2 + 1) 2) ∧
      (fun x : ℝ => x ^ 2 + 1) 2 = 5 ∧
      (∀ x ∈ Set.Icc (-10 : ℝ) 10,
        (fun x : ℝ => x ^ 2 + 1) x ≤ (fun x : ℝ => x ^ 2 + 1) 10) ∧
      (∀ x ∈ Set.Icc (-10 : ℝ) 10,
        (fun x : ℝ => x ^ 2 + 1) x ≤ (fun x : ℝ => x ^ 2 + 1) (-10)) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simpa using add_le_add_right (sq_nonneg x) 1
  refine ⟨by simp, ?_⟩
  refine ⟨?_, ?_⟩
  · intro x hx
    have hx_sq : x ^ 2 ≤ 4 := example_3_3_3_sq_le_4 hx
    have hx_sq' : x ^ 2 + 1 ≤ 4 + 1 := by
      simpa [add_comm] using add_le_add_right hx_sq 1
    have hx_sq'' : x ^ 2 + 1 ≤ (2 : ℝ) ^ 2 + 1 := by
      convert hx_sq' using 1; norm_num
    simpa using hx_sq''
  refine ⟨by norm_num, ?_⟩
  refine ⟨?_, ?_⟩
  · intro x hx
    have hx_sq : x ^ 2 ≤ 100 := example_3_3_3_sq_le_100 hx
    have hx_sq' : x ^ 2 + 1 ≤ 100 + 1 := by
      simpa [add_comm] using add_le_add_right hx_sq 1
    have hx_sq'' : x ^ 2 + 1 ≤ (10 : ℝ) ^ 2 + 1 := by
      convert hx_sq' using 1; norm_num
    simpa using hx_sq''
  · intro x hx
    have hx_sq : x ^ 2 ≤ 100 := example_3_3_3_sq_le_100 hx
    have hx_sq' : x ^ 2 + 1 ≤ 100 + 1 := by
      simpa [add_comm] using add_le_add_right hx_sq 1
    have hx_sq'' : x ^ 2 + 1 ≤ (-10 : ℝ) ^ 2 + 1 := by
      convert hx_sq' using 1; norm_num
    simpa using hx_sq''

/-- Example 3.3.4. The identity function `f : ℝ → ℝ`, given by `f x = x`, achieves neither
a minimum nor a maximum on `ℝ`, illustrating that bounded intervals are required to guarantee
extrema. -/
lemma example_3_3_4 :
    (¬ ∃ c : ℝ, ∀ x : ℝ, (fun x : ℝ => x) c ≤ (fun x : ℝ => x) x) ∧
      (¬ ∃ d : ℝ, ∀ x : ℝ, (fun x : ℝ => x) x ≤ (fun x : ℝ => x) d) := by
  refine ⟨?_, ?_⟩
  · intro h
    rcases h with ⟨c, hc⟩
    have hc_le : c ≤ c - 1 := by
      simpa using hc (c - 1)
    have hcontr : c < c := lt_of_le_of_lt hc_le (sub_lt_self c zero_lt_one)
    exact lt_irrefl _ hcontr
  · intro h
    rcases h with ⟨d, hd⟩
    have hd_le : d + 1 ≤ d := by
      simpa using hd (d + 1)
    have hcontr : d < d := lt_of_lt_of_le (lt_add_one d) hd_le
    exact lt_irrefl _ hcontr

/-- Example 3.3.5. The function `f : (0, 1) → ℝ` given by `f x = 1 / x` is continuous on the
open interval but achieves neither a minimum nor a maximum. The values are unbounded as `x`
approaches `0`, while as `x → 1` the values tend to `1` with `f x > 1` for all `x ∈ (0, 1)`, so
no point of the domain yields the value `1`. This shows the need for a closed interval in the
extreme value theorem. -/
lemma example_3_3_5 :
    ContinuousOn (fun x : ℝ => (1 : ℝ) / x) (Set.Ioo 0 1) ∧
      (¬ ∃ c ∈ Set.Ioo 0 1, ∀ x ∈ Set.Ioo 0 1,
        (fun x : ℝ => (1 : ℝ) / x) c ≤ (fun x : ℝ => (1 : ℝ) / x) x) ∧
      (¬ ∃ d ∈ Set.Ioo 0 1, ∀ x ∈ Set.Ioo 0 1,
        (fun x : ℝ => (1 : ℝ) / x) x ≤ (fun x : ℝ => (1 : ℝ) / x) d) ∧
      (∀ M : ℝ, ∃ x ∈ Set.Ioo 0 1, M ≤ (fun x : ℝ => (1 : ℝ) / x) x) ∧
      (∀ x ∈ Set.Ioo 0 1, 1 < (fun x : ℝ => (1 : ℝ) / x) x) ∧
      (∀ ε > 0, ∃ x ∈ Set.Ioo 0 1,
        |(fun x : ℝ => (1 : ℝ) / x) x - 1| < ε) := by
  have hcont :
      ContinuousOn (fun x : ℝ => (1 : ℝ) / x) (Set.Ioi (0 : ℝ)) := by
    have h :=
        (continuousOn_id : ContinuousOn (fun x : ℝ => x) (Set.Ioi (0 : ℝ)))
    have hne : ∀ x ∈ Set.Ioi (0 : ℝ), x ≠ 0 := fun x hx => ne_of_gt hx
    simpa [one_div] using h.inv₀ hne
  have hsubset : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := by
    intro x hx
    exact hx.1
  refine ⟨hcont.mono hsubset, ?_⟩
  refine ⟨?_, ?_⟩
  · intro h
    rcases h with ⟨c, hc_mem, hc_le⟩
    have hc_pos : 0 < c := hc_mem.1
    have hc_lt_one : c < 1 := hc_mem.2
    let y : ℝ := (c + 1) / 2
    have hy_pos : 0 < y := by
      have hsum_pos : 0 < c + 1 := by linarith [hc_pos]
      have htwo_pos : 0 < (2 : ℝ) := by norm_num
      simpa [y] using div_pos hsum_pos htwo_pos
    have hy_lt_one : y < 1 := by
      have hsum_lt : c + 1 < (1 : ℝ) + 1 := by
        simpa [add_comm] using add_lt_add_right hc_lt_one 1
      have htwo_pos : 0 < (2 : ℝ) := by norm_num
      have hy :=
          div_lt_div_of_pos_right hsum_lt htwo_pos
      simpa [y] using hy
    have hy_gt_c : c < y := by
      have hlt : 2 * c < c + 1 := by
        have := add_lt_add_left hc_lt_one c
        simpa [add_comm, add_left_comm, add_assoc, two_mul] using this
      have htwo_pos : 0 < (2 : ℝ) := by norm_num
      have hy := div_lt_div_of_pos_right hlt htwo_pos
      simpa [y, two_mul, add_comm, add_left_comm, add_assoc] using hy
    have hy_mem : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy_pos, hy_lt_one⟩
    have hy_lt_value :
        (fun x : ℝ => (1 : ℝ) / x) y < (fun x : ℝ => (1 : ℝ) / x) c := by
      have hy_lt := one_div_lt_one_div_of_lt hc_pos hy_gt_c
      simpa [y] using hy_lt
    exact (not_le_of_gt hy_lt_value) (hc_le y hy_mem)
  refine ⟨?_, ?_⟩
  · intro h
    rcases h with ⟨d, hd_mem, hd_le⟩
    have hd_pos : 0 < d := hd_mem.1
    have hd_lt_one : d < 1 := hd_mem.2
    let y : ℝ := d / 2
    have hy_pos : 0 < y := by
      have htwo_pos : 0 < (2 : ℝ) := by norm_num
      simpa [y] using div_pos hd_pos htwo_pos
    have hy_lt_one : y < 1 := by
      have hy_lt_half :
          y < (1 : ℝ) / 2 := by
        have htwo_pos : 0 < (2 : ℝ) := by norm_num
        have hy' := div_lt_div_of_pos_right hd_lt_one htwo_pos
        simpa [y] using hy'
      have hhalf_lt_one : (1 : ℝ) / 2 < 1 := by norm_num
      exact lt_of_lt_of_le hy_lt_half (le_of_lt hhalf_lt_one)
    have hy_lt_d : y < d := by
      simpa [y] using half_lt_self hd_pos
    have hy_mem : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy_pos, hy_lt_one⟩
    have hy_gt :
        (fun x : ℝ => (1 : ℝ) / x) d < (fun x : ℝ => (1 : ℝ) / x) y := by
      have hy_lt := one_div_lt_one_div_of_lt hy_pos hy_lt_d
      simpa [y] using hy_lt
    exact (not_le_of_gt hy_gt) (hd_le y hy_mem)
  refine ⟨?_, ?_⟩
  · intro M
    simpa only [one_div] using Real.exists_mem_Ioo_inv_ge (b := 1) zero_lt_one M
  refine ⟨?_, ?_⟩
  · intro x hx
    have hpos : 0 < x := hx.1
    have hlt : x < 1 := hx.2
    have hmult :
        x * ((1 : ℝ) / x) < 1 * ((1 : ℝ) / x) :=
      mul_lt_mul_of_pos_right hlt (by simpa [one_div] using inv_pos.mpr hpos)
    simpa [one_div, hpos.ne', mul_comm, mul_left_comm, mul_assoc] using hmult
  · have hcontAt :
        ContinuousAt (fun x : ℝ => (1 : ℝ) / x) 1 := by
      have h := (continuous_id : Continuous fun x : ℝ => x)
      have hne : ((fun x : ℝ => x) 1) ≠ 0 := by simp
      have hcont := h.continuousAt.inv₀ hne
      convert hcont using 1
      · simp [one_div]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ :=
        (Metric.continuousAt_iff).1 hcontAt ε hε
    set δ' := min (δ / 2) ((1 : ℝ) / 2)
    have hδ'_pos : 0 < δ' := by
      have hδ_half_pos : 0 < δ / 2 := half_pos hδ_pos
      have hhalf_pos : 0 < (1 : ℝ) / 2 := by norm_num
      unfold δ'
      exact lt_min_iff.2 ⟨hδ_half_pos, hhalf_pos⟩
    have hδ'_le_halfδ : δ' ≤ δ / 2 := by
      unfold δ'
      exact min_le_left _ _
    have hδ'_lt_δ : δ' < δ := by
      have hlt : δ / 2 < δ := half_lt_self hδ_pos
      exact lt_of_le_of_lt hδ'_le_halfδ hlt
    have hδ'_le_half : δ' ≤ (1 : ℝ) / 2 := by
      unfold δ'
      exact min_le_right _ _
    set x := 1 - δ'
    have hx_lt_one : x < 1 := by
      simpa [x] using sub_lt_self (1 : ℝ) hδ'_pos
    have hx_pos : 0 < x := by
      have hδ_lt_one :
          δ' < 1 := lt_of_le_of_lt hδ'_le_half (by norm_num : (1 : ℝ) / 2 < 1)
      simpa [x] using sub_pos.mpr hδ_lt_one
    have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx_pos, hx_lt_one⟩
    have hx_abs_one : |1 - x| = δ' := by
      have hx1 : 1 - x = δ' := by simp [x]
      simpa [hx1] using abs_of_nonneg (show 0 ≤ δ' from le_of_lt hδ'_pos)
    have hx_abs : |x - 1| = δ' := by
      simpa [abs_sub_comm] using hx_abs_one
    have hdist_lt :
        dist x 1 < δ := by
      simpa [Real.dist_eq, hx_abs] using hδ'_lt_δ
    have hbound :
        dist ((fun x : ℝ => (1 : ℝ) / x) x)
            ((fun x : ℝ => (1 : ℝ) / x) 1) < ε :=
      hδ hdist_lt
    refine ⟨x, hx_mem, ?_⟩
    have hf1 :
        (fun x : ℝ => (1 : ℝ) / x) 1 = (1 : ℝ) := by simp
    simpa [Real.dist_eq, one_div, hf1] using hbound

private lemma example_3_3_6_function_eq_inv (x : ℝ) :
    (if x = 0 then 0 else (1 : ℝ) / x) = x⁻¹ := by
  by_cases hx : x = 0 <;> simp [hx, one_div]

/-- Example 3.3.6. On the closed, bounded interval `[0, 1]`, consider
`f : [0, 1] → ℝ` given by `f x = 1 / x` for `x > 0` and `f 0 = 0`. The function is not
continuous at `0`, and because the values blow up near `0`, it fails to attain a maximum
on `[0, 1]` despite the domain being compact. -/
lemma example_3_3_6 :
    (¬ ContinuousAt (fun x : ℝ => x⁻¹) 0) ∧
      (¬ ∃ d ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        x⁻¹ ≤ d⁻¹) ∧
      (∀ M : ℝ, ∃ x ∈ Set.Icc (0 : ℝ) 1, M ≤ x⁻¹) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [NormedField.continuousAt_inv]
    simp
  · intro hmax
    rcases hmax with ⟨d, hd, hle⟩
    obtain ⟨x, hx, hbound⟩ :=
      Real.exists_mem_Ioo_inv_ge (b := 1) zero_lt_one (d⁻¹ + 1)
    have hlt : d⁻¹ < x⁻¹ := lt_of_lt_of_le (lt_add_one _) hbound
    exact (not_le_of_gt hlt) (hle x ⟨hx.1.le, hx.2.le⟩)
  · intro M
    obtain ⟨x, hx, hMx⟩ := Real.exists_mem_Ioo_inv_ge (b := 1) zero_lt_one M
    exact ⟨x, ⟨hx.1.le, hx.2.le⟩, hMx⟩

section

variable {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
  (hf : ContinuousOn f (Set.Icc a b)) (ha : f a < 0) (hb : 0 < f b)

/- Lemma 3.3.7 (Bolzano's intermediate value theorem). For a continuous function
`f : [a, b] → ℝ` with `f a < 0` and `0 < f b`, there exists a point `c` strictly between
`a` and `b` such that `f c = 0`. -/
#check (intermediate_value_Ioo hab.le hf ⟨ha, hb⟩ : ∃ c ∈ Set.Ioo a b, f c = 0)

end

/-- Theorem 3.3.8 (Bolzano's intermediate value theorem). Let `f : [a, b] → ℝ` be
continuous. If a real number `y` satisfies `f a < y < f b` or `f a > y > f b`, then there is
some `c` strictly between `a` and `b` such that `f c = y`. -/
theorem theorem_3_3_8 {a b y : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hy : (f a < y ∧ y < f b) ∨ (f a > y ∧ y > f b)) :
    ∃ c ∈ Set.Ioo a b, f c = y := by
  rcases hy with hy | hy
  · exact intermediate_value_Ioo hab.le hf hy
  · exact intermediate_value_Ioo' hab.le hf ⟨hy.2, hy.1⟩

/-- Example 3.3.9 (Bisection method). For `f x = x ^ 3 - 2 x ^ 2 + x - 1`, we have
`f 1 = -1` and `f 2 = 1`, so by the intermediate value theorem there is a root
`c ∈ (1, 2)`. Evaluating at midpoints shows sign changes on nested intervals:
`f (3/2) < 0`, `f (7/4) < 0`, and `0 < f (15/8)`, so the root lies in
`(7/4, 15/8)`, numerically near `1.7549`. -/
lemma example_3_3_9 :
    (fun x : ℝ => x ^ 3 - 2 * x ^ 2 + x - 1) 1 = -1 ∧
      (fun x : ℝ => x ^ 3 - 2 * x ^ 2 + x - 1) 2 = 1 ∧
      (fun x : ℝ => x ^ 3 - 2 * x ^ 2 + x - 1) ((3 : ℝ) / 2) < 0 ∧
      (fun x : ℝ => x ^ 3 - 2 * x ^ 2 + x - 1) ((7 : ℝ) / 4) < 0 ∧
      0 < (fun x : ℝ => x ^ 3 - 2 * x ^ 2 + x - 1) ((15 : ℝ) / 8) ∧
      ContinuousOn (fun x : ℝ => x ^ 3 - 2 * x ^ 2 + x - 1) (Set.Icc (1 : ℝ) 2) ∧
      ∃ c ∈ Set.Ioo (1 : ℝ) 2, (fun x : ℝ => x ^ 3 - 2 * x ^ 2 + x - 1) c = 0 := by
  classical
  let f : ℝ → ℝ := fun x => x ^ 3 - 2 * x ^ 2 + x - 1
  have hf1 : f 1 = -1 := by norm_num [f]
  have hf2 : f 2 = 1 := by norm_num [f]
  have hf_three_half_val : f ((3 : ℝ) / 2) = (-5 : ℝ) / 8 := by norm_num [f]
  have hf_three_half : f ((3 : ℝ) / 2) < 0 := by
    have : (-5 : ℝ) / 8 < 0 := by norm_num
    simpa [hf_three_half_val] using this
  have hf_seven_fourths_val : f ((7 : ℝ) / 4) = (-1 : ℝ) / 64 := by norm_num [f]
  have hf_seven_fourths : f ((7 : ℝ) / 4) < 0 := by
    have : (-1 : ℝ) / 64 < 0 := by norm_num
    simpa [hf_seven_fourths_val] using this
  have hf_fifteen_eighths_val : f ((15 : ℝ) / 8) = (223 : ℝ) / 512 := by norm_num [f]
  have hf_fifteen_eighths : 0 < f ((15 : ℝ) / 8) := by
    have : 0 < (223 : ℝ) / 512 := by norm_num
    simp [hf_fifteen_eighths_val]
  have hcont_fun : Continuous fun x : ℝ => f x := by
    have h₁ : Continuous fun x : ℝ => x ^ 3 := by simpa using (continuous_id.pow 3)
    have h₂ : Continuous fun x : ℝ => x ^ 2 := by simpa using (continuous_id.pow 2)
    have hterm : Continuous fun x : ℝ => 2 * x ^ 2 := continuous_const.mul h₂
    have hsub : Continuous fun x : ℝ => x ^ 3 - 2 * x ^ 2 := h₁.sub hterm
    have hadd : Continuous fun x : ℝ => (x ^ 3 - 2 * x ^ 2) + x := hsub.add continuous_id
    have hfinal : Continuous fun x : ℝ => (x ^ 3 - 2 * x ^ 2 + x) - 1 :=
      hadd.sub continuous_const
    simpa [f, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hfinal
  have hcont : ContinuousOn f (Set.Icc (1 : ℝ) 2) := hcont_fun.continuousOn
  have hroot : ∃ c ∈ Set.Ioo (1 : ℝ) 2, f c = 0 := by
    have hlt : f 1 < (0 : ℝ) := by
      have : (-1 : ℝ) < 0 := by norm_num
      simp [hf1]
    have hgt : (0 : ℝ) < f 2 := by
      have : (0 : ℝ) < 1 := by norm_num
      simp [hf2]
    have hy :
        (f 1 < (0 : ℝ) ∧ (0 : ℝ) < f 2) ∨ (f 1 > (0 : ℝ) ∧ (0 : ℝ) > f 2) :=
      Or.inl ⟨hlt, hgt⟩
    have hab : (1 : ℝ) < 2 := by norm_num
    simpa [f] using
      theorem_3_3_8 (a := (1 : ℝ)) (b := 2) (y := 0) (f := f) hab hcont hy
  refine ⟨by simpa [f] using hf1, ?_⟩
  refine ⟨by simpa [f] using hf2, ?_⟩
  refine ⟨by simpa [f] using hf_three_half, ?_⟩
  refine ⟨by simpa [f] using hf_seven_fourths, ?_⟩
  refine ⟨by simpa [f] using hf_fifteen_eighths, ?_⟩
  refine ⟨by simpa [f] using hcont, ?_⟩
  simpa [f] using hroot

/- Proposition 3.3.10. A real polynomial of odd degree has a real root. -/
#check (Polynomial.exists_eval_eq_zero_of_odd_natDegree :
  ∀ {p : Polynomial ℝ}, Odd p.natDegree → p.leadingCoeff ≠ 0 → ∃ x : ℝ, p.eval x = 0)

/- Example 3.3.11. For any natural number `k > 0` and any `y > 0`, there exists `x > 0`
such that `x ^ k = y`, which follows from Bolzano's intermediate value theorem applied to
`x ↦ x ^ k - y`. -/
#check (Real.exists_pos_pow_eq :
  ∀ {k : ℕ}, 0 < k → ∀ {y : ℝ}, 0 < y → ∃ x : ℝ, 0 < x ∧ x ^ k = y)

/-- Example 3.3.12. The function
`f x = sin (1 / x)` for `x ≠ 0` and `f 0 = 0` is discontinuous at `0`, yet it still
has the intermediate value property: whenever `a < b` and `y` lies strictly between
`f a` and `f b` (in either order), there exists some `c ∈ (a, b)` with `f c = y`. -/
lemma example_3_3_12 :
    (¬ ContinuousAt Real.sinInv 0) ∧
      (∀ {a b y : ℝ}, a < b →
        ((Real.sinInv a < y ∧ y < Real.sinInv b) ∨
          (Real.sinInv a > y ∧ y > Real.sinInv b)) →
          ∃ c ∈ Set.Ioo a b, Real.sinInv c = y) := by
  exact ⟨Real.not_continuousAt_sinInv_zero, Real.sinInv_intermediate_value⟩

/-- Corollary 3.3.13. If `f : [a, b] → ℝ` is continuous, then the image `f '' [a, b]` is
either a closed and bounded interval or a single point. -/
lemma corollary_3_3_13 {a b : ℝ} (hle : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    (∃ c d : ℝ, c ≤ d ∧ f '' Set.Icc a b = Set.Icc c d) ∨
      ∃ c : ℝ, f '' Set.Icc a b = {c} := by
  have himage := hf.image_Icc hle
  have hnonempty : (f '' Set.Icc a b).Nonempty :=
    (Set.nonempty_Icc.mpr hle).image f
  have horder : sInf (f '' Set.Icc a b) ≤ sSup (f '' Set.Icc a b) := by
    obtain ⟨y, hy⟩ := hnonempty
    rw [himage] at hy
    exact hy.1.trans hy.2
  exact Or.inl ⟨_, _, horder, himage⟩

end Section03
end Chap03
