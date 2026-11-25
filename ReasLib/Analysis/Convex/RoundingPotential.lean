module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

public section

noncomputable section

/-- The scalar logarithmic objective on `[0, 1)` for centrally symmetric rounding. -/
@[expose] def centralSymmetryRoundingObjective (n : ℕ) (σ : ℝ) (α : ℝ) : ℝ :=
  Real.log (1 + α * ((n : ℝ) * (1 + σ) - 1)) +
    ((n : ℝ) - 1) * Real.log (1 - α)

/-- The explicit critical point `α* = σ / (n (1 + σ) - 1)` of the scalar rounding objective. -/
@[expose] def centralSymmetryRoundingAlphaStar (n : ℕ) (σ : ℝ) : ℝ :=
  σ / ((n : ℝ) * (1 + σ) - 1)

-- Proof sketch: use `2 ≤ n` and `0 ≤ σ` to show
-- `0 ≤ σ / (n (1 + σ) - 1) < 1`, equivalently that the explicit critical point lies in
-- `Set.Ico 0 1`.
/-- The critical point `α*` belongs to `[0, 1)` when `2 ≤ n` and `0 ≤ σ`. -/
theorem centralSymmetryRoundingAlphaStar_mem_Ico
    {n : ℕ} {σ : ℝ} (hn : 2 ≤ n) (hσ : 0 ≤ σ) :
    centralSymmetryRoundingAlphaStar n σ ∈ Set.Ico (0 : ℝ) 1 := by
  let c : ℝ := (n : ℝ) * (1 + σ) - 1
  have hcoeff_pos : 0 < c := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hσ' : 1 ≤ 1 + σ := by linarith
    nlinarith
  have hlt_gap : σ < c := by
    have hn1 : 0 < (n : ℝ) - 1 := by
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hσ' : 0 < 1 + σ := by linarith
    have : 0 < ((n : ℝ) - 1) * (1 + σ) := by positivity
    nlinarith [show c - σ = ((n : ℝ) - 1) * (1 + σ) by
      dsimp [c]
      ring]
  constructor
  · -- The numerator and denominator are both nonnegative.
    rw [centralSymmetryRoundingAlphaStar]
    exact div_nonneg hσ hcoeff_pos.le
  · -- The gap estimate `σ < n (1 + σ) - 1` gives the strict upper bound.
    rw [centralSymmetryRoundingAlphaStar]
    exact (div_lt_iff₀ hcoeff_pos).2 (by simpa using hlt_gap)

namespace CentralSymmetryRounding

/-- Both logarithmic arguments of the rounding objective are positive on `[0, 1)` when
`1 ≤ n` and `-1 ≤ σ`. -/
lemma log_arguments_pos
    {n : ℕ} {σ α : ℝ} (hn : 1 ≤ n) (hσ : -1 ≤ σ) (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    0 < 1 - α ∧ 0 < 1 + α * ((n : ℝ) * (1 + σ) - 1) := by
  rcases hα with ⟨hα0, hα1⟩
  have hα_nonneg : 0 ≤ α := hα0
  have hσ' : 0 ≤ 1 + σ := by linarith
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hmul : 0 ≤ α * ((n : ℝ) * (1 + σ)) := by
    exact mul_nonneg hα_nonneg (mul_nonneg (by linarith) hσ')
  constructor
  · linarith
  · nlinarith

/-- The derivative of the rounding objective on `[0, 1)` is the difference of the two
logarithmic derivatives when the first logarithmic argument is positive. -/
lemma hasDerivAt_objective
    {n : ℕ} {σ α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hlog : 0 < 1 + α * (((n : ℝ) * (1 + σ)) - 1)) :
    HasDerivAt (centralSymmetryRoundingObjective n σ)
      ((((n : ℝ) * (1 + σ) - 1) / (1 + α * (((n : ℝ) * (1 + σ) - 1))) -
          (((n : ℝ) - 1) / (1 - α)))) α := by
  let c : ℝ := (n : ℝ) * (1 + σ) - 1
  have hpos : 0 < 1 - α := by
    linarith [hα.2]
  have hlog₁ : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x * c)) (c / (1 + α * c)) α := by
    have hinner : HasDerivAt (fun x : ℝ ↦ 1 + x * c) c α := by
      simpa [c, mul_comm, mul_left_comm, mul_assoc] using
        ((hasDerivAt_id α).mul_const c).const_add 1
    exact hinner.log hlog.ne'
  have hlog₂ : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((-1) / (1 - α)) α := by
    have hinner : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) α := by
      simpa using (hasDerivAt_id α).const_sub 1
    exact hinner.log hpos.ne'
  have hscaled :
      HasDerivAt (fun x : ℝ ↦ ((n : ℝ) - 1) * Real.log (1 - x))
        (((n : ℝ) - 1) * (((-1) / (1 - α)))) α := by
    exact hlog₂.const_mul ((n : ℝ) - 1)
  have hsum :
      HasDerivAt
        (fun x : ℝ ↦
          Real.log (1 + x * c) + ((n : ℝ) - 1) * Real.log (1 - x))
        (c / (1 + α * c) + ((n : ℝ) - 1) * (((-1) / (1 - α)))) α := by
    exact hlog₁.fun_add hscaled
  have hobjective :
      (fun x : ℝ ↦ Real.log (1 + x * c) + ((n : ℝ) - 1) * Real.log (1 - x)) =
        centralSymmetryRoundingObjective n σ := by
    -- Rewrite the objective in logarithmic form.
    funext x
    simp [centralSymmetryRoundingObjective, c, add_comm]
  rw [← hobjective]
  simpa [c, sub_eq_add_neg, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hsum

/-- On `(0, 1)`, the derivative of the rounding objective is the difference of the two
logarithmic derivatives when `1 ≤ n` and `-1 ≤ σ`. -/
lemma deriv_objective
    {n : ℕ} {σ α : ℝ} (hn : 1 ≤ n) (hσ : -1 ≤ σ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (centralSymmetryRoundingObjective n σ) α =
      (((n : ℝ) * (1 + σ) - 1) / (1 + α * (((n : ℝ) * (1 + σ) - 1))) -
        (((n : ℝ) - 1) / (1 - α))) := by
  -- Rewrite the derivative through the explicit `HasDerivAt` computation above.
  have hlog := (log_arguments_pos hn hσ ⟨le_of_lt hα.1, hα.2⟩).2
  simpa using (hasDerivAt_objective
    (n := n) (σ := σ) (α := α) ⟨le_of_lt hα.1, hα.2⟩ hlog).deriv

/-- Multiplying `α*` by its nonzero denominator recovers `σ`. -/
lemma alphaStar_mul_coeff
    {n : ℕ} {σ : ℝ} (hcoeff : ((n : ℝ) * (1 + σ) - 1) ≠ 0) :
    centralSymmetryRoundingAlphaStar n σ * (((n : ℝ) * (1 + σ) - 1)) = σ := by
  -- Cancel the nonzero coefficient in the closed form `α* = σ / (n (1 + σ) - 1)`.
  dsimp [centralSymmetryRoundingAlphaStar]
  field_simp [hcoeff]

/-- The first logarithmic argument at `α*` equals `1 + σ` when its affine coefficient is nonzero. -/
lemma alphaStar_log_argument
    {n : ℕ} {σ : ℝ} (hcoeff : ((n : ℝ) * (1 + σ) - 1) ≠ 0) :
    1 + centralSymmetryRoundingAlphaStar n σ * (((n : ℝ) * (1 + σ)) - 1) = 1 + σ := by
  rw [alphaStar_mul_coeff hcoeff]

/-- The difference of two objective derivatives on `(0, 1)` factors as `y - x` times a sum
of nonnegative rational terms when `1 ≤ n` and `-1 ≤ σ`. -/
private lemma deriv_sub_deriv_factorization
    {n : ℕ} {σ x y : ℝ} (hn : 1 ≤ n) (hσ : -1 ≤ σ)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (centralSymmetryRoundingObjective n σ) x -
        deriv (centralSymmetryRoundingObjective n σ) y =
      (y - x) *
        (((((n : ℝ) * (1 + σ) - 1) ^ 2) /
              ((1 + x * (((n : ℝ) * (1 + σ) - 1))) *
                (1 + y * (((n : ℝ) * (1 + σ) - 1)))) +
            (((n : ℝ) - 1) / ((1 - x) * (1 - y))))) := by
  let c : ℝ := (n : ℝ) * (1 + σ) - 1
  have hxlog :
      0 < 1 + x * c := by
    simpa [c] using
      (log_arguments_pos hn hσ ⟨le_of_lt hx.1, hx.2⟩).2
  have hylog :
      0 < 1 + y * c := by
    simpa [c] using
      (log_arguments_pos hn hσ ⟨le_of_lt hy.1, hy.2⟩).2
  have hxone : 1 - x ≠ 0 := by linarith [hx.2]
  have hyone : 1 - y ≠ 0 := by linarith [hy.2]
  let u : ℝ := 1 + x * c
  let v : ℝ := 1 + y * c
  let m : ℝ := (n : ℝ) - 1
  have hfirst :
      c / u - c / v =
        (y - x) * (c ^ 2 / (u * v)) := by
    field_simp [u, v, hxlog.ne', hylog.ne']
    ring
  have hsecond :
      -m / (1 - x) + m / (1 - y) =
        (y - x) * (m / ((1 - x) * (1 - y))) := by
    field_simp [m, hxone, hyone]
    ring
  -- Split the derivative difference into the two rational difference terms and factor `y - x`.
  have hfactor :
      (c / u - m / (1 - x)) - (c / v - m / (1 - y)) =
        (y - x) * (c ^ 2 / (u * v) + m / ((1 - x) * (1 - y))) := by
    calc
      (c / u - m / (1 - x)) - (c / v - m / (1 - y)) =
        (c / u - c / v) + (-m / (1 - x) + m / (1 - y)) := by
          ring
      _ =
        (y - x) * (c ^ 2 / (u * v)) + (y - x) * (m / ((1 - x) * (1 - y))) := by
          rw [hfirst, hsecond]
      _ =
        (y - x) * (c ^ 2 / (u * v) + m / ((1 - x) * (1 - y))) := by
          ring
  rw [deriv_objective hn hσ hx,
    deriv_objective hn hσ hy]
  simpa [u, v, m, c] using hfactor

/-- The derivative of the rounding objective is strictly antitone on `(0, 1)` when `1 ≤ n`,
`-1 ≤ σ`, and at least one weighted logarithmic term is nonconstant. -/
lemma strictAntiOn_deriv_objective
    {n : ℕ} {σ : ℝ} (hn : 1 ≤ n) (hσ : -1 ≤ σ)
    (hstrict : ((n : ℝ) * (1 + σ) - 1 ≠ 0) ∨ 1 < n) :
    StrictAntiOn (deriv (centralSymmetryRoundingObjective n σ)) (Set.Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hxlog :=
    (log_arguments_pos hn hσ ⟨le_of_lt hx.1, hx.2⟩).2
  have hylog :=
    (log_arguments_pos hn hσ ⟨le_of_lt hy.1, hy.2⟩).2
  have hxone : 0 < 1 - x := by linarith [hx.2]
  have hyone : 0 < 1 - y := by linarith [hy.2]
  have hn_nonneg : 0 ≤ (n : ℝ) - 1 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hfirst_nonneg :
      0 ≤
        (((n : ℝ) * (1 + σ) - 1) ^ 2) /
          ((1 + x * (((n : ℝ) * (1 + σ) - 1))) * (1 + y * (((n : ℝ) * (1 + σ) - 1)))) := by
    exact div_nonneg (sq_nonneg _) (mul_pos hxlog hylog).le
  have hsecond_nonneg :
      0 ≤ ((n : ℝ) - 1) / ((1 - x) * (1 - y)) := by
    exact div_nonneg hn_nonneg (mul_pos hxone hyone).le
  have hsum_pos :
      0 <
        ((((n : ℝ) * (1 + σ) - 1) ^ 2) /
              ((1 + x * (((n : ℝ) * (1 + σ) - 1))) *
                (1 + y * (((n : ℝ) * (1 + σ) - 1)))) +
            (((n : ℝ) - 1) / ((1 - x) * (1 - y)))) := by
    rcases hstrict with hcoeff | hn_strict
    · have hfirst_pos :
        0 <
          (((n : ℝ) * (1 + σ) - 1) ^ 2) /
            ((1 + x * (((n : ℝ) * (1 + σ) - 1))) *
              (1 + y * (((n : ℝ) * (1 + σ) - 1)))) := by
        exact div_pos (sq_pos_iff.mpr hcoeff) (mul_pos hxlog hylog)
      linarith
    · have hn1_pos : 0 < (n : ℝ) - 1 := by
        have hn' : (1 : ℝ) < n := by exact_mod_cast hn_strict
        linarith
      have hsecond_pos : 0 < ((n : ℝ) - 1) / ((1 - x) * (1 - y)) := by
        exact div_pos hn1_pos (mul_pos hxone hyone)
      linarith
  have hdiff_pos :
      0 <
        deriv (centralSymmetryRoundingObjective n σ) x -
          deriv (centralSymmetryRoundingObjective n σ) y := by
    rw [deriv_sub_deriv_factorization hn hσ hx hy]
    exact mul_pos (sub_pos.mpr hxy) hsum_pos
  exact sub_pos.mp hdiff_pos

/-- The derivative of the rounding objective vanishes at `α*` when `2 ≤ n` and `0 ≤ σ`,
including the left endpoint when `σ = 0`. -/
lemma deriv_objective_alphaStar
    {n : ℕ} {σ : ℝ} (hn : 2 ≤ n) (hσ : 0 ≤ σ) :
    deriv (centralSymmetryRoundingObjective n σ) (centralSymmetryRoundingAlphaStar n σ) = 0 := by
  let c : ℝ := (n : ℝ) * (1 + σ) - 1
  have hcoeff_pos : 0 < c := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hσ' : 1 ≤ 1 + σ := by linarith
    nlinarith
  have hcoeff : ((n : ℝ) * (1 + σ) - 1) ≠ 0 := by
    simpa [c] using hcoeff_pos.ne'
  have hαstar :
      centralSymmetryRoundingAlphaStar n σ ∈ Set.Ico (0 : ℝ) 1 :=
    centralSymmetryRoundingAlphaStar_mem_Ico hn hσ
  have hlog : 0 < 1 + centralSymmetryRoundingAlphaStar n σ * c := by
    -- The first logarithmic argument at `α*` is exactly `1 + σ`.
    rw [alphaStar_log_argument (n := n) (σ := σ) hcoeff]
    linarith
  have hone_sub :
      1 - centralSymmetryRoundingAlphaStar n σ = ((n : ℝ) - 1) * (1 + σ) / c := by
    -- Rewrite the second denominator in terms of the affine coefficient.
    dsimp [centralSymmetryRoundingAlphaStar, c]
    field_simp [hcoeff_pos.ne']
    ring_nf
  have hformula :
      deriv (centralSymmetryRoundingObjective n σ) (centralSymmetryRoundingAlphaStar n σ) =
        c / (1 + σ) - ((n : ℝ) - 1) / (((n : ℝ) - 1) * (1 + σ) / c) := by
    -- The derivative computation at `α*` reduces to a single rational identity.
    simpa [c, hone_sub, alphaStar_log_argument (n := n) (σ := σ) hcoeff]
      using
        (hasDerivAt_objective
          (n := n) (σ := σ) (α := centralSymmetryRoundingAlphaStar n σ) hαstar hlog).deriv
  have hn1_pos : 0 < (n : ℝ) - 1 := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hσ1_pos : 0 < 1 + σ := by
    linarith
  rw [hformula]
  field_simp [hcoeff_pos.ne', hn1_pos.ne', hσ1_pos.ne']
  ring

-- Proof sketch: write `V` as the sum of two logarithmic terms composed with affine maps taking
-- `[0, 1)` into `(0, ∞)`. The hypothesis `-1 ≤ σ` keeps the first logarithmic argument positive on
-- `Set.Ico 0 1`, `1 ≤ n` keeps the second logarithmic coefficient nonnegative, and the extra
-- nonconstancy hypothesis rules out the degenerate constant case. Strict concavity then follows
-- from strict concavity of `Real.log` on `Set.Ioi 0` together with stability under affine
-- reparametrization and addition.
/-- The rounding objective is strictly concave on `[0, 1)` when `1 ≤ n`, `-1 ≤ σ`, and at
least one weighted logarithmic term is nonconstant. -/
theorem strictConcaveOn_objective
    {n : ℕ} {σ : ℝ} (hn : 1 ≤ n) (hσ : -1 ≤ σ)
    (hstrict : ((n : ℝ) * (1 + σ) - 1 ≠ 0) ∨ 1 < n) :
    StrictConcaveOn ℝ (Set.Ico (0 : ℝ) 1) (centralSymmetryRoundingObjective n σ) := by
  have hcont :
      ContinuousOn (centralSymmetryRoundingObjective n σ) (Set.Ico (0 : ℝ) 1) := by
    intro α hα
    have hlogα :=
      (log_arguments_pos hn hσ hα).2
    exact
      (hasDerivAt_objective
        (n := n) (σ := σ) (α := α) hα hlogα).continuousAt.continuousWithinAt
  have hanti :
      StrictAntiOn (deriv (centralSymmetryRoundingObjective n σ))
        (interior (Set.Ico (0 : ℝ) 1)) := by
    simpa using
      (strictAntiOn_deriv_objective
        (n := n) (σ := σ) hn hσ hstrict)
  exact hanti.strictConcaveOn_of_deriv (convex_Ico (0 : ℝ) 1) hcont

/-- The critical point `α*` maximizes the rounding objective on `[0, 1)` when `2 ≤ n` and
`0 ≤ σ`. -/
lemma isMaxOn_alphaStar
    {n : ℕ} {σ : ℝ} (hn : 2 ≤ n) (hσ : 0 ≤ σ) :
    IsMaxOn (centralSymmetryRoundingObjective n σ) (Set.Ico (0 : ℝ) 1)
      (centralSymmetryRoundingAlphaStar n σ) := by
  have hn₁ : 1 ≤ n := le_trans (by norm_num) hn
  have hσ₁ : -1 ≤ σ := by linarith
  have hn_strict : 1 < n := by linarith
  have hαstar :
      centralSymmetryRoundingAlphaStar n σ ∈ Set.Ico (0 : ℝ) 1 :=
    centralSymmetryRoundingAlphaStar_mem_Ico hn hσ
  have hcoeff :
      ((n : ℝ) * (1 + σ) - 1) ≠ 0 := by
    have hcoeff_pos : 0 < (n : ℝ) * (1 + σ) - 1 := by
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hσ' : 1 ≤ 1 + σ := by linarith
      nlinarith
    exact hcoeff_pos.ne'
  have hlog :
      0 < 1 + centralSymmetryRoundingAlphaStar n σ * (((n : ℝ) * (1 + σ) - 1)) := by
    -- The logarithmic domain condition at `α*` is exactly the already simplified first argument.
    rw [alphaStar_log_argument (n := n) (σ := σ) hcoeff]
    linarith
  have hderivAtRaw :
      HasDerivAt (centralSymmetryRoundingObjective n σ)
        ((((n : ℝ) * (1 + σ) - 1) /
              (1 + centralSymmetryRoundingAlphaStar n σ * (((n : ℝ) * (1 + σ) - 1))) -
            (((n : ℝ) - 1) / (1 - centralSymmetryRoundingAlphaStar n σ))))
        (centralSymmetryRoundingAlphaStar n σ) :=
    hasDerivAt_objective
      (n := n) (σ := σ) (α := centralSymmetryRoundingAlphaStar n σ) hαstar hlog
  have hexpr_zero :
      (((n : ℝ) * (1 + σ) - 1) /
              (1 + centralSymmetryRoundingAlphaStar n σ * (((n : ℝ) * (1 + σ) - 1))) -
            (((n : ℝ) - 1) / (1 - centralSymmetryRoundingAlphaStar n σ))) = 0 := by
    -- Match the explicit derivative value with the previously proved vanishing statement.
    rw [← hderivAtRaw.deriv, deriv_objective_alphaStar hn hσ]
  have hderivAtStar :
      HasDerivAt (centralSymmetryRoundingObjective n σ) 0
        (centralSymmetryRoundingAlphaStar n σ) := by
    simpa [hexpr_zero] using hderivAtRaw
  have hstrictConcave :=
    strictConcaveOn_objective (n := n) (σ := σ) hn₁ hσ₁ (Or.inr hn_strict)
  have hconcave : ConcaveOn ℝ (Set.Ico (0 : ℝ) 1) (centralSymmetryRoundingObjective n σ) :=
    hstrictConcave.concaveOn
  intro β hβ
  rcases lt_trichotomy β (centralSymmetryRoundingAlphaStar n σ) with hlt | heq | hgt
  · -- On the left, the secant slope into `α*` is nonnegative because the derivative at `α*` is `0`.
    have hslope :
        0 ≤
          slope (centralSymmetryRoundingObjective n σ) β
            (centralSymmetryRoundingAlphaStar n σ) := by
      simpa using hconcave.le_slope_of_hasDerivAt hβ hαstar hlt hderivAtStar
    have hden : 0 < centralSymmetryRoundingAlphaStar n σ - β := sub_pos.mpr hlt
    have hnum :
        0 ≤
          centralSymmetryRoundingObjective n σ (centralSymmetryRoundingAlphaStar n σ) -
            centralSymmetryRoundingObjective n σ β := by
      rw [slope_def_field] at hslope
      rcases (div_nonneg_iff.mp hslope) with hcase | hcase
      · exact hcase.1
      · linarith [hden, hcase.2]
    exact sub_nonneg.mp hnum
  · -- Equality is the trivial middle case of the trichotomy.
    simp [heq]
  · -- On the right, the secant slope out of `α*` is nonpositive because the derivative
    -- at `α*` is `0`.
    have hslope :
        slope (centralSymmetryRoundingObjective n σ)
            (centralSymmetryRoundingAlphaStar n σ) β ≤
          0 := by
      simpa using hconcave.slope_le_of_hasDerivAt hαstar hβ hgt hderivAtStar
    have hden : 0 < β - centralSymmetryRoundingAlphaStar n σ := sub_pos.mpr hgt
    have hnum :
        centralSymmetryRoundingObjective n σ β -
            centralSymmetryRoundingObjective n σ (centralSymmetryRoundingAlphaStar n σ) ≤
          0 := by
      rw [slope_def_field] at hslope
      rcases (div_nonpos_iff.mp hslope) with hcase | hcase
      · linarith [hden, hcase.2]
      · exact hcase.1
    exact sub_nonpos.mp hnum

-- Proof sketch: compute `V'(α)` on the genuine logarithmic domain, namely points of `[0, 1)` for
-- which the first logarithmic argument `1 + α (n (1 + σ) - 1)` is positive. On that domain, the
-- critical-point equation reduces to a linear equation in `α`, whose unique solution is
-- `α = σ / (n (1 + σ) - 1)`. The coefficient hypothesis keeps the displayed closed form defined.
/-- On the positive logarithmic domain in `[0, 1)`, the first-order equation for the rounding
objective holds exactly at `α*` when `1 ≤ n` and the affine coefficient is nonzero. -/
theorem firstOrderCondition_iff
    {n : ℕ} {σ : ℝ} (hn : 1 ≤ n)
    (hcoeff : ((n : ℝ) * (1 + σ) - 1) ≠ 0) {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hlog : 0 < 1 + α * ((n : ℝ) * (1 + σ) - 1)) :
    ((n : ℝ) - 1) / (1 - α) =
        (((n : ℝ) * (1 + σ) - 1) / (1 + α * ((n : ℝ) * (1 + σ) - 1))) ↔
      α = centralSymmetryRoundingAlphaStar n σ := by
  have hcross :
      ((n : ℝ) - 1) / (1 - α) =
          (((n : ℝ) * (1 + σ) - 1) / (1 + α * ((n : ℝ) * (1 + σ) - 1))) ↔
        α * (((n : ℝ) * (1 + σ) - 1)) = σ := by
    have hone : 1 - α ≠ 0 := by linarith [hα.2]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn₀ : (n : ℝ) ≠ 0 := by linarith
    rw [div_eq_div_iff hone hlog.ne']
    have hfactor :
        ((n : ℝ) - 1) * (1 + α * ((n : ℝ) * (1 + σ) - 1)) -
            ((n : ℝ) * (1 + σ) - 1) * (1 - α) =
          (n : ℝ) * (α * ((n : ℝ) * (1 + σ) - 1) - σ) := by ring
    rw [← sub_eq_zero, hfactor, mul_eq_zero, or_iff_right hn₀, sub_eq_zero]
  constructor
  · intro hEq
    -- Divide the linear identity by the nonzero coefficient to recover the closed form for `α*`.
    rw [centralSymmetryRoundingAlphaStar]
    exact (eq_div_iff hcoeff).2 (by simpa [mul_comm] using hcross.mp hEq)
  · intro hEq
    subst hEq
    -- The closed form for `α*` satisfies the cross-multiplied first-order equation by construction.
    exact hcross.mpr (by
      simpa [mul_comm] using
        (alphaStar_mul_coeff (n := n) (σ := σ) hcoeff))

end CentralSymmetryRounding

-- Proof sketch: strict concavity gives uniqueness of a feasible maximizer on the convex set
-- `[0, 1)`. The first-order characterization identifies the only critical point with
-- `σ / (n (1 + σ) - 1)`, and the separate membership theorem shows that this point is feasible.
/-- When `2 ≤ n` and `0 ≤ σ`, a feasible point maximizes the rounding objective on `[0, 1)`
if and only if it equals `α* = σ / (n (1 + σ) - 1)`. -/
theorem centralSymmetryRoundingObjective_isMaxOn_iff
    {n : ℕ} {σ : ℝ} (hn : 2 ≤ n) (hσ : 0 ≤ σ) {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    IsMaxOn (centralSymmetryRoundingObjective n σ) (Set.Ico (0 : ℝ) 1) α ↔
      α = centralSymmetryRoundingAlphaStar n σ := by
  have hstrict :
      StrictConcaveOn ℝ (Set.Ico (0 : ℝ) 1) (centralSymmetryRoundingObjective n σ) := by
    have hn₁ : 1 ≤ n := le_trans (by norm_num) hn
    have hσ₁ : -1 ≤ σ := by linarith
    have hn_strict : 1 < n := by linarith
    exact CentralSymmetryRounding.strictConcaveOn_objective
      (n := n) (σ := σ) hn₁ hσ₁ (Or.inr hn_strict)
  constructor
  · intro hmax
    -- Strict concavity leaves room for at most one feasible maximizer, so compare with `α*`.
    exact
      hstrict.eq_of_isMaxOn hmax
        (CentralSymmetryRounding.isMaxOn_alphaStar (n := n) (σ := σ) hn hσ)
        hα (centralSymmetryRoundingAlphaStar_mem_Ico (n := n) (σ := σ) hn hσ)
  · intro hEq
    -- The reverse implication is the explicit maximizer theorem.
    subst hEq
    exact CentralSymmetryRounding.isMaxOn_alphaStar (n := n) (σ := σ) hn hσ

-- Proof sketch: substitute `α* = σ / (n (1 + σ) - 1)` into the two logarithmic factors,
-- simplify `1 + α* (n (1 + σ) - 1) = 1 + σ` and
-- `1 - α* = ((n - 1) (1 + σ)) / (n (1 + σ) - 1)`, then evaluate `V(α*)`. Only the
-- nondegeneracy of `n (1 + σ) - 1` is needed for the substitution.
/-- At `α*`, the objective has the closed form obtained by substituting `1 + σ` and
`(n - 1) (1 + σ) / (n (1 + σ) - 1)` into the logarithms, assuming only a nonzero
affine coefficient. -/
theorem centralSymmetryRoundingObjective_alphaStar_value
    {n : ℕ} {σ : ℝ} (hcoeff : ((n : ℝ) * (1 + σ) - 1) ≠ 0) :
    centralSymmetryRoundingObjective n σ (centralSymmetryRoundingAlphaStar n σ) =
      Real.log (1 + σ) +
        ((n : ℝ) - 1) *
          Real.log
            (((n : ℝ) - 1) * (1 + σ) / ((n : ℝ) * (1 + σ) - 1)) := by
  let c : ℝ := (n : ℝ) * (1 + σ) - 1
  -- Substitute the explicit critical point and rewrite the two logarithmic arguments separately.
  have harg₁ : 1 + centralSymmetryRoundingAlphaStar n σ * c = 1 + σ := by
    dsimp [centralSymmetryRoundingAlphaStar, c]
    field_simp [hcoeff]
  have harg₂ :
      1 - centralSymmetryRoundingAlphaStar n σ = ((n : ℝ) - 1) * (1 + σ) / c := by
    dsimp [centralSymmetryRoundingAlphaStar, c]
    field_simp [hcoeff]
    ring_nf
  rw [centralSymmetryRoundingObjective, harg₁, harg₂]
