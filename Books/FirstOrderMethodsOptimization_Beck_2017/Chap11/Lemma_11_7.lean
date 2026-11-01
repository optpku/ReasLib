import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import ReasLib.Analysis.Optimization.QuadraticStepRecurrence

/- Helper for Lemma 11.7: the number of halving steps among the first `m` transitions. -/
#check (QuadraticStepRecurrence.halvingCount : (ℕ → ℝ) → ℕ → ℕ)

/- Helper for Lemma 11.7: the number of strict-half-ratio steps among the first `m`
transitions. -/
#check (QuadraticStepRecurrence.strictHalfRatioCount : (ℕ → ℝ) → ℕ → ℕ)

/- Helper for Lemma 11.7: the quadratic recurrence makes the sequence antitone. -/
#check (QuadraticStepRecurrence.quadratic_step_recurrence_antitone :
  ∀ {a : ℕ → ℝ} {γ : ℝ}, 0 < γ →
    (∀ k : ℕ, a k - a (k + 1) ≥ (1 / γ) * (a (k + 1)) ^ 2) → Antitone a)

/- Helper for Lemma 11.7: a strict-half-ratio step yields a uniform reciprocal increment. -/
#check (QuadraticStepRecurrence.reciprocal_increment_ge_one_div_two_gamma_of_strict_half_ratio :
  ∀ {a : ℕ → ℝ} {γ : ℝ}, 0 < γ →
    (∀ k : ℕ, a k - a (k + 1) ≥ (1 / γ) * (a (k + 1)) ^ 2) →
    ∀ k : ℕ, 0 < a k → 0 < a (k + 1) → a k / 2 < a (k + 1) →
      1 / (2 * γ) ≤ 1 / a (k + 1) - 1 / a k)

/- Helper for Lemma 11.7: every halving step contributes one factor `1 / 2` to the prefix
bound. -/
#check (QuadraticStepRecurrence.geometric_prefix_bound_of_halving_count :
  ∀ {a : ℕ → ℝ} {γ : ℝ}, 0 < γ →
    (∀ k : ℕ, a k - a (k + 1) ≥ (1 / γ) * (a (k + 1)) ^ 2) →
    ∀ m : ℕ, a m ≤ ((1 / 2 : ℝ) ^ QuadraticStepRecurrence.halvingCount a m) * a 0)

/- Helper for Lemma 11.7: every strict-half-ratio step contributes one reciprocal increment of
size at least `1 / (2γ)`. -/
#check (QuadraticStepRecurrence.reciprocal_prefix_bound_of_strict_half_ratio_count :
  ∀ {a : ℕ → ℝ} {γ : ℝ}, 0 < γ →
    (∀ k : ℕ, a k - a (k + 1) ≥ (1 / γ) * (a (k + 1)) ^ 2) →
    ∀ m : ℕ, 0 < a m →
      (QuadraticStepRecurrence.strictHalfRatioCount a m : ℝ) / (2 * γ) ≤ 1 / a m - 1 / a 0)

/- Helper for Lemma 11.7: the logarithmic lower bound on the iteration count forces the
geometric term below `ε`. -/
#check (Real.geometric_term_le_epsilon_of_log_bound :
  ∀ {a0 ε : ℝ}, 0 < a0 → 0 < ε → ∀ {m : ℕ},
    (2 / Real.log 2) * (Real.log a0 + Real.log (1 / ε)) ≤ (m : ℝ) →
      ((1 / 2 : ℝ) ^ ((m : ℝ) / 2)) * a0 ≤ ε)

/- Lemma 11.7 (1): if a nonnegative scalar sequence satisfies
`a k - a (k + 1) ≥ (1 / γ) * a (k + 1)^2` for every `k` and some positive `γ`, then for every
`n ≥ 2` one has
`a n ≤ max {((1 / 2)^((n - 1) / 2)) * a 0, 4γ / (n - 1)}`. -/
#check (QuadraticStepRecurrence.le_max_geometric_or_sublinear :
  ∀ {a : ℕ → ℝ} {γ : ℝ}, 0 < γ → (∀ k : ℕ, 0 ≤ a k) →
    (∀ k : ℕ, a k - a (k + 1) ≥ (1 / γ) * (a (k + 1)) ^ 2) →
    ∀ {n : ℕ}, 2 ≤ n →
      a n ≤ max (((1 / 2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2)) * a 0)
        (4 * γ / ((n - 1 : ℕ) : ℝ)))

/- Lemma 11.7 (2): if `ε > 0` and
`n ≥ max {(2 / log 2) * (log (a 0) + log (1 / ε)), 4γ / ε} + 1`,
then the same recurrence implies `a n ≤ ε`. -/
#check (QuadraticStepRecurrence.le_epsilon_of_iteration_bound :
  ∀ {a : ℕ → ℝ} {γ ε : ℝ}, 0 < γ → 0 < ε → (∀ k : ℕ, 0 ≤ a k) →
    (∀ k : ℕ, a k - a (k + 1) ≥ (1 / γ) * (a (k + 1)) ^ 2) →
    ∀ {n : ℕ},
      max ((2 / Real.log 2) * (Real.log (a 0) + Real.log (1 / ε))) (4 * γ / ε) + 1 ≤
        (n : ℝ) → a n ≤ ε)

/- Source interfaces with positive scalar parameters. -/
noncomputable section

section

variable {a : ℕ → ℝ} {γ : PosReal}

variable (ha_nonneg : ∀ k : ℕ, 0 ≤ a k)
variable (hstep : ∀ k : ℕ, a k - a (k + 1) ≥ (1 / (γ : ℝ)) * (a (k + 1)) ^ 2)

/- Helper for Lemma 11.7: the number of halving steps among the first `m` transitions. -/
#check (QuadraticStepRecurrence.halvingCount : (ℕ → ℝ) → ℕ → ℕ)

/- Helper for Lemma 11.7: the number of strict-half-ratio steps among the first `m`
transitions. -/
#check (QuadraticStepRecurrence.strictHalfRatioCount : (ℕ → ℝ) → ℕ → ℕ)

/- Helper for Lemma 11.7: the quadratic recurrence makes the sequence antitone. -/
#check (fun {b : ℕ → ℝ} {δ : PosReal}
    (hstep : ∀ k : ℕ, b k - b (k + 1) ≥ (1 / (δ : ℝ)) * (b (k + 1)) ^ 2) =>
  (QuadraticStepRecurrence.quadratic_step_recurrence_antitone
    (a := b) (γ := (δ : ℝ)) (hγ := PosReal.coe_pos δ) hstep : Antitone b))

/- Helper for Lemma 11.7: a strict-half-ratio step yields a uniform reciprocal increment. -/
#check (fun {b : ℕ → ℝ} {δ : PosReal}
    (hstep : ∀ k : ℕ, b k - b (k + 1) ≥ (1 / (δ : ℝ)) * (b (k + 1)) ^ 2)
    (k : ℕ)
    (hak : 0 < b k)
    (hak_succ : 0 < b (k + 1))
    (hhalf : b k / 2 < b (k + 1)) =>
  (QuadraticStepRecurrence.reciprocal_increment_ge_one_div_two_gamma_of_strict_half_ratio
    (γ := (δ : ℝ)) (hγ := PosReal.coe_pos δ) hstep k hak hak_succ hhalf :
  1 / (2 * (δ : ℝ)) ≤ 1 / b (k + 1) - 1 / b k))

/- Helper for Lemma 11.7: every halving step contributes one factor `1 / 2` to the prefix
bound. -/
#check (fun {b : ℕ → ℝ} {δ : PosReal}
    (hstep : ∀ k : ℕ, b k - b (k + 1) ≥ (1 / (δ : ℝ)) * (b (k + 1)) ^ 2)
    (m : ℕ) =>
  (QuadraticStepRecurrence.geometric_prefix_bound_of_halving_count
    (γ := (δ : ℝ)) (hγ := PosReal.coe_pos δ) hstep m :
  b m ≤ ((1 / 2 : ℝ) ^ QuadraticStepRecurrence.halvingCount b m) * b 0))

/- Helper for Lemma 11.7: every strict-half-ratio step contributes one reciprocal increment of
size at least `1 / (2γ)`. -/
#check (fun {b : ℕ → ℝ} {δ : PosReal}
    (hstep : ∀ k : ℕ, b k - b (k + 1) ≥ (1 / (δ : ℝ)) * (b (k + 1)) ^ 2)
    (m : ℕ) (hm_pos : 0 < b m) =>
  (QuadraticStepRecurrence.reciprocal_prefix_bound_of_strict_half_ratio_count
    (γ := (δ : ℝ)) (hγ := PosReal.coe_pos δ) hstep m hm_pos :
  (QuadraticStepRecurrence.strictHalfRatioCount b m : ℝ) / (2 * (δ : ℝ)) ≤
    1 / b m - 1 / b 0))

/- Helper for Lemma 11.7: the logarithmic lower bound on the iteration count forces the
geometric term below `ε`. -/
lemma geometric_term_le_epsilon_of_log_bound
    {a0 : ℝ} (ha0 : 0 < a0) (ε : PosReal) {m : ℕ}
    (hlog :
      (2 / Real.log 2) * (Real.log a0 + Real.log (1 / (ε : ℝ))) ≤ (m : ℝ)) :
    ((1 / 2 : ℝ) ^ ((m : ℝ) / 2)) * a0 ≤ ε := by
  -- Convert the threshold into a bound on the logarithm of `a0 * (1 / ε)`.
  have hε_pos : 0 < (ε : ℝ) := PosReal.coe_pos ε
  have hlog2_pos : 0 < Real.log 2 := by
    exact Real.log_pos (by norm_num)
  have hscaled :
      Real.log a0 + Real.log (1 / (ε : ℝ)) ≤ ((m : ℝ) / 2) * Real.log 2 := by
    have hquot :
        (2 * (Real.log a0 + Real.log (1 / (ε : ℝ)))) / Real.log 2 ≤ (m : ℝ) := by
      have hrewrite :
          (2 / Real.log 2) * (Real.log a0 + Real.log (1 / (ε : ℝ))) =
            (2 * (Real.log a0 + Real.log (1 / (ε : ℝ)))) / Real.log 2 := by
        ring
      rw [hrewrite] at hlog
      exact hlog
    have hmul :
        2 * (Real.log a0 + Real.log (1 / (ε : ℝ))) ≤ (m : ℝ) * Real.log 2 := by
      exact (div_le_iff₀ hlog2_pos).mp hquot
    calc
      Real.log a0 + Real.log (1 / (ε : ℝ)) =
          (2 * (Real.log a0 + Real.log (1 / (ε : ℝ)))) / 2 := by
        ring
      _ ≤ ((m : ℝ) * Real.log 2) / 2 := by
        exact div_le_div_of_nonneg_right hmul (by norm_num)
      _ = ((m : ℝ) / 2) * Real.log 2 := by
        ring
  -- Compare the logarithms of the concrete quantities appearing in the target inequality.
  have hlog_compare :
      Real.log (a0 * (1 / (ε : ℝ))) ≤ Real.log ((2 : ℝ) ^ ((m : ℝ) / 2)) := by
    rw [show Real.log (a0 * (1 / (ε : ℝ))) = Real.log (a0 * ((ε : ℝ)⁻¹)) by simp [one_div]]
    rw [Real.log_mul ha0.ne' (inv_ne_zero ε.2.ne')]
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    simpa [one_div] using hscaled
  have hmul_le :
      a0 * (1 / (ε : ℝ)) ≤ (2 : ℝ) ^ ((m : ℝ) / 2) := by
    exact (Real.log_le_log_iff (mul_pos ha0 (one_div_pos.mpr hε_pos))
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)).mp hlog_compare
  -- Rewrite the target as a division by `2 ^ (m / 2)` and divide the previous inequality.
  have hpow_pos : 0 < (2 : ℝ) ^ ((m : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have hbound :
      a0 / ((2 : ℝ) ^ ((m : ℝ) / 2)) ≤ ε := by
    have hmul_eps : a0 ≤ ε * ((2 : ℝ) ^ ((m : ℝ) / 2)) := by
      calc
        a0 = (a0 * (1 / (ε : ℝ))) * ε := by
          field_simp [hε_pos.ne']
        _ ≤ ((2 : ℝ) ^ ((m : ℝ) / 2)) * ε := by
          gcongr
        _ = ε * ((2 : ℝ) ^ ((m : ℝ) / 2)) := by
          ring
    exact (div_le_iff₀ hpow_pos).mpr (by simpa [mul_comm, mul_left_comm, mul_assoc] using hmul_eps)
  have hhalf :
      (1 / 2 : ℝ) ^ ((m : ℝ) / 2) = ((2 : ℝ) ^ ((m : ℝ) / 2))⁻¹ := by
    rw [show (1 / 2 : ℝ) = ((2 : ℝ)⁻¹) by norm_num, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    ((1 / 2 : ℝ) ^ ((m : ℝ) / 2)) * a0 = a0 / ((2 : ℝ) ^ ((m : ℝ) / 2)) := by
      rw [hhalf]
      ring
    _ ≤ ε := hbound

-- Proof sketch: the quadratic recurrence is antitone, and each index is either a halving step or
-- a strict-half-ratio step. The halving steps give the geometric term while the strict-half-ratio
-- steps give the sublinear term, so the value at `n` is bounded by the maximum of the two.
 /- Lemma 11.7 (1): if a nonnegative scalar sequence satisfies
`a k - a (k + 1) ≥ (1 / γ) * a (k + 1)^2` for every `k` and some positive `γ`, then for every
`n ≥ 2` one has
`a n ≤ max {((1 / 2)^((n - 1) / 2)) * a 0, 4γ / (n - 1)}`. -/
#check (fun {b : ℕ → ℝ} {δ : PosReal}
    (ha_nonneg : ∀ k : ℕ, 0 ≤ b k)
    (hstep : ∀ k : ℕ, b k - b (k + 1) ≥ (1 / (δ : ℝ)) * (b (k + 1)) ^ 2)
    {n : ℕ} (hn : 2 ≤ n) =>
  (QuadraticStepRecurrence.le_max_geometric_or_sublinear
    (γ := (δ : ℝ)) (hγ := PosReal.coe_pos δ) ha_nonneg hstep hn :
  b n ≤
    max (((1 / 2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2)) * b 0)
      (4 * (δ : ℝ) / ((n - 1 : ℕ) : ℝ))))

-- Proof sketch: apply part (1) at the given index `n`, then force each of the two terms in the
-- maximum to be at most `ε`. The geometric term is controlled by rearranging
-- `((1 / 2)^((n - 1) / 2)) * a 0 ≤ ε` into the logarithmic lower bound on `n`, while the
-- sublinear term is controlled by `4γ / ε ≤ n - 1`.
include ha_nonneg hstep

/-- Lemma 11.7 (2): if `ε > 0` and
`n ≥ max {(2 / log 2) * (log (a 0) + log (1 / ε)), 4γ / ε} + 1`,
then the same recurrence implies `a n ≤ ε`. -/
lemma nonnegative_sequence_le_epsilon_of_quadratic_step_recurrence
    (ε : PosReal)
    {n : ℕ}
    (hn :
      max
          ((2 / Real.log 2) * (Real.log (a 0) + Real.log (1 / (ε : ℝ))))
          (4 * (γ : ℝ) / (ε : ℝ)) +
        1 ≤
        (n : ℝ)) :
    a n ≤ ε := by
  -- First extract the natural-number lower bound needed for part (1).
  have hthreshold_pos : 0 < 4 * (γ : ℝ) / (ε : ℝ) := by
    exact div_pos (mul_pos (by norm_num) (PosReal.coe_pos γ)) (PosReal.coe_pos ε)
  have hone_lt_n : (1 : ℝ) < n := by
    have hmax_pos :
        0 < max
            ((2 / Real.log 2) * (Real.log (a 0) + Real.log (1 / (ε : ℝ))))
            (4 * (γ : ℝ) / (ε : ℝ)) := by
      exact lt_of_lt_of_le hthreshold_pos (le_max_right _ _)
    linarith
  have hn_nat_lt : (1 : ℕ) < n := by
    exact_mod_cast hone_lt_n
  have hn_nat : 2 ≤ n := Nat.succ_le_of_lt hn_nat_lt
  -- Apply the first part and reduce the `max` bound termwise to `ε`.
  have hmain :=
    QuadraticStepRecurrence.le_max_geometric_or_sublinear
      (γ := (γ : ℝ)) (hγ := PosReal.coe_pos γ) ha_nonneg hstep hn_nat
  have hmax_le :
      max
          ((2 / Real.log 2) * (Real.log (a 0) + Real.log (1 / (ε : ℝ))))
          (4 * (γ : ℝ) / (ε : ℝ)) ≤
        (n : ℝ) - 1 := by
    linarith
  have hgeom_threshold :
      (2 / Real.log 2) * (Real.log (a 0) + Real.log (1 / (ε : ℝ))) ≤
        (((n - 1 : ℕ) : ℝ)) := by
    have hgeom_to_sub : (2 / Real.log 2) * (Real.log (a 0) + Real.log (1 / (ε : ℝ))) ≤
        (n : ℝ) - 1 := by
      exact le_trans (le_max_left _ _) hmax_le
    have hcast_sub : (n : ℝ) - 1 = (((n - 1 : ℕ) : ℝ)) := by
      have h1 : 1 ≤ n := by omega
      rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, ← Nat.cast_sub h1]
    rw [hcast_sub] at hgeom_to_sub
    exact hgeom_to_sub
  have hsub_threshold :
      4 * (γ : ℝ) / (ε : ℝ) ≤ (((n - 1 : ℕ) : ℝ)) := by
    have hsub_to_sub : 4 * (γ : ℝ) / (ε : ℝ) ≤ (n : ℝ) - 1 := by
      exact le_trans (le_max_right _ _) hmax_le
    have hcast_sub : (n : ℝ) - 1 = (((n - 1 : ℕ) : ℝ)) := by
      have h1 : 1 ≤ n := by omega
      rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, ← Nat.cast_sub h1]
    rw [hcast_sub] at hsub_to_sub
    exact hsub_to_sub
  have hgeom_le_eps :
      ((1 / 2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2)) * a 0 ≤ ε := by
    by_cases ha0_zero : a 0 = 0
    · simpa [ha0_zero] using (show (0 : ℝ) ≤ ε by exact (PosReal.coe_pos ε).le)
    · have ha0_pos : 0 < a 0 := lt_of_le_of_ne (ha_nonneg 0) (Ne.symm ha0_zero)
      exact geometric_term_le_epsilon_of_log_bound ha0_pos ε hgeom_threshold
  have hsub_le_eps :
      4 * (γ : ℝ) / (((n - 1 : ℕ) : ℝ)) ≤ ε := by
    have hm_pos : 0 < (((n - 1 : ℕ) : ℝ)) := by
      have hm_nat : 1 ≤ n - 1 := by
        omega
      exact_mod_cast hm_nat
    have hmul :
        4 * (γ : ℝ) ≤ ε * (((n - 1 : ℕ) : ℝ)) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (div_le_iff₀ (PosReal.coe_pos ε)).mp hsub_threshold
    exact (div_le_iff₀ hm_pos).mpr (by simpa [mul_comm, mul_left_comm, mul_assoc] using hmul)
  have hmax_target :
      max (((1 / 2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2)) * a 0)
        (4 * (γ : ℝ) / (((n - 1 : ℕ) : ℝ))) ≤ ε := by
    exact max_le hgeom_le_eps hsub_le_eps
  exact le_trans hmain hmax_target

end

end
