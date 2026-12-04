/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.Probability.InfiniteDivisibility.CharacteristicFunction
import ReasLib.Analysis.Complex.ExpTaylor
import ReasLib.Analysis.Complex.LogLift
import ReasLib.Analysis.SpecialFunctions.Logarithm
import ReasLib.MeasureTheory.Measure.CharacteristicFunction.Convergence
import ReasLib.Probability.Distributions.CompoundPoisson
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Limits of powers of characteristic functions

For a sequence of characteristic functions on the real line, pointwise convergence
of the `n`th powers to a limit continuous at zero is equivalent to pointwise
convergence of the increments from one multiplied by `n` to a limit continuous
at zero. The power limit is nonvanishing and is the exponential of the scaled
increment limit. This gives a characterization of infinitely divisible
characteristic functions by power limits and shows that infinite divisibility
of probability laws is preserved under weak sequential limits.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 16.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-- The unique coordinate map `EuclideanSpace ℝ (Fin 1) → ℝ` is
measurable. -/
private theorem measurable_euclidean1ToReal :
    Measurable (euclidean1ToReal : EuclideanSpace ℝ (Fin 1) → ℝ) := by
  -- Proof comment: `euclidean1ToReal` is evaluation at the unique coordinate of `ℝ¹`.
  exact (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).measurable

/-- Continuity at `0` on `ℝ` yields the one-dimensional
`PartiallyContinuousAtZero` condition after reading the unique coordinate of `ℝ¹`. -/
private theorem partiallyContinuousAtZero_comp_euclidean1ToReal
    {φ : ℝ → ℂ} (hφ0 : ContinuousAt φ 0) :
    PartiallyContinuousAtZero (fun x : EuclideanSpace ℝ (Fin 1) ↦ φ (euclidean1ToReal x)) := by
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  -- Proof comment: in dimension one the unique coordinate axis is the original real line.
  simpa [euclidean1ToReal, realToEuclidean1] using hφ0

/-- Pushing a one-dimensional Euclidean law forward along the unique
coordinate map recovers its characteristic function on `ℝ` by evaluating at `realToEuclidean1`. -/
private theorem charFun_map_euclidean1ToReal
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) (t : ℝ) :
    charFun
      (μ.map measurable_euclidean1ToReal.aemeasurable : Measure ℝ) t =
      charFun (μ : Measure (EuclideanSpace ℝ (Fin 1))) (realToEuclidean1 t) := by
  -- Proof comment: rewrite the pushforward characteristic function via `integral_map`,
  -- then identify the Euclidean inner product with the unique coordinate.
  change
    charFun (Measure.map euclidean1ToReal (μ : Measure (EuclideanSpace ℝ (Fin 1)))) t =
      charFun (μ : Measure (EuclideanSpace ℝ (Fin 1))) (realToEuclidean1 t)
  rw [MeasureTheory.charFun_apply_real, MeasureTheory.charFun_apply,
    MeasureTheory.integral_map
      measurable_euclidean1ToReal.aemeasurable (by fun_prop)]
  congr with x
  congr 1
  have hinner :
      inner ℝ x (realToEuclidean1 t) = t * euclidean1ToReal x := by
    simpa [euclidean1ToReal, realToEuclidean1] using
      (EuclideanSpace.inner_single_right (i := (0 : Fin 1)) t x)
  exact congrArg (fun z : ℂ ↦ z * Complex.I) (by exact_mod_cast hinner.symm)

/-- For a nonnegative real rate `a`, the centered compound-Poisson exponential
attached to a characteristic function is again a characteristic function. -/
private theorem isCFP_compoundPoissonExponent
    {χ : ℝ → ℂ} (hχ : IsCFP χ) {a : ℝ} (ha : 0 ≤ a) :
    IsCFP (fun t ↦ Complex.exp ((a : ℂ) * (χ t - 1))) := by
  rcases hχ with ⟨μ, hμ⟩
  refine ⟨compoundPoissonMeasure ((Real.toNNReal a • μ.toFiniteMeasure : FiniteMeasure ℝ) :
    Measure ℝ), ?_⟩
  funext t
  -- Proof comment: the specialized compound-Poisson law realizes the desired centered
  -- exponential characteristic function.
  simpa [hμ] using
    charFun_compoundPoissonMeasure_real_smul_probability μ ha t

/-- After transporting the compound-Poisson approximants to `ℝ¹`, the
pointwise characteristic functions converge to the transported exponential limit. -/
private theorem tendsto_charFun_pushRealToEuclidean1_of_linearizedLimit
    {φs : ℕ → ℝ → ℂ} {ψ : ℝ → ℂ} {μs : ℕ → ProbabilityMeasure ℝ} {r : ℝ}
    (hμs :
      ∀ n : ℕ,
        charFun (μs n : Measure ℝ) =
          fun t ↦ Complex.exp ((((r * n : ℝ) : ℂ) * (φs n t - 1))))
    (hlin : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ (n : ℂ) * (φs n t - 1)) atTop (𝓝 (ψ t))) :
    ∀ x : EuclideanSpace ℝ (Fin 1),
      Tendsto (fun n ↦ charFun (pushRealToEuclidean1 (μs n) : Measure (EuclideanSpace ℝ (Fin 1))) x) atTop
        (𝓝 (Complex.exp ((r : ℂ) * ψ (euclidean1ToReal x)))) := by
  intro x
  have hpoint :
      Tendsto
        (fun n : ℕ ↦ Complex.exp ((((r * n : ℝ) : ℂ) * (φs n (euclidean1ToReal x) - 1))))
        atTop (𝓝 (Complex.exp ((r : ℂ) * ψ (euclidean1ToReal x)))) := by
    have hscaled :
        Tendsto (fun n : ℕ ↦ (r : ℂ) * ((n : ℂ) * (φs n (euclidean1ToReal x) - 1)))
          atTop (𝓝 ((r : ℂ) * ψ (euclidean1ToReal x))) :=
      (hlin (euclidean1ToReal x)).const_mul (r : ℂ)
    simpa only [Function.comp_def, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc] using
      Complex.continuous_exp.continuousAt.tendsto.comp hscaled
  have hrewrite :
      (fun n ↦ charFun (pushRealToEuclidean1 (μs n) : Measure (EuclideanSpace ℝ (Fin 1))) x) =
        fun n : ℕ ↦ Complex.exp ((((r * n : ℝ) : ℂ) * (φs n (euclidean1ToReal x) - 1))) := by
    funext n
    calc
      charFun (pushRealToEuclidean1 (μs n) : Measure (EuclideanSpace ℝ (Fin 1))) x
          = charFun (μs n : Measure ℝ) (euclidean1ToReal x) := by
              simpa using charFun_map_realToEuclidean1 (μ := μs n) x
      _ = Complex.exp ((((r * n : ℝ) : ℂ) * (φs n (euclidean1ToReal x) - 1))) := by
            rw [hμs n]
  rw [hrewrite]
  exact hpoint

/-- A pointwise scaled-increment limit `ψ` continuous at zero yields a probability measure on
`ℝ¹` with characteristic function `x ↦ exp (r * ψ (euclidean1ToReal x))` for `r ≥ 0`. -/
private theorem existsEuclidean1ProbabilityMeasure_of_linearizedLimit
    {φs : ℕ → ℝ → ℂ} {ψ : ℝ → ℂ} {r : ℝ}
    (hφs : ∀ n : ℕ, IsCFP (φs n))
    (hlin : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ (n : ℂ) * (φs n t - 1)) atTop (𝓝 (ψ t)))
    (hψ0 : ContinuousAt ψ 0) (hr : 0 ≤ r) :
    ∃ Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)),
      ∀ x : EuclideanSpace ℝ (Fin 1), charFun (Q : Measure (EuclideanSpace ℝ (Fin 1))) x =
        Complex.exp ((r : ℂ) * ψ (euclidean1ToReal x)) := by
  classical
  have hχs (n : ℕ) : IsCFP (fun t ↦ Complex.exp ((((r * n : ℝ) : ℂ) * (φs n t - 1)))) :=
    isCFP_compoundPoissonExponent (hφs n) (mul_nonneg hr (Nat.cast_nonneg n))
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦ Classical.choose (hχs n)
  have hμs :
      ∀ n : ℕ,
        charFun (μs n : Measure ℝ) =
          fun t ↦ Complex.exp ((((r * n : ℝ) : ℂ) * (φs n t - 1))) := by
    intro n
    exact Classical.choose_spec (hχs n)
  let Ps : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) := fun n ↦ pushRealToEuclidean1 (μs n)
  have hchar :
      ∀ x : EuclideanSpace ℝ (Fin 1),
        Tendsto (fun n ↦ charFun (Ps n : Measure (EuclideanSpace ℝ (Fin 1))) x) atTop
          (𝓝 (Complex.exp ((r : ℂ) * ψ (euclidean1ToReal x)))) :=
    tendsto_charFun_pushRealToEuclidean1_of_linearizedLimit hμs hlin
  have hψE0 :
      PartiallyContinuousAtZero (fun x : EuclideanSpace ℝ (Fin 1) ↦
        Complex.exp ((r : ℂ) * ψ (euclidean1ToReal x))) := by
    refine
      (partiallyContinuousAtZero_comp_euclidean1ToReal
        (φ := fun t : ℝ ↦ Complex.exp ((r : ℂ) * ψ t)) ?_)
    exact Complex.continuous_exp.continuousAt.comp (hψ0.const_mul (r : ℂ))
  rcases exists_probabilityMeasure_of_tendsto_charFun (d := 1) Ps hchar hψE0 with
    ⟨Q, hQchar, _⟩
  exact ⟨Q, hQchar⟩

/-- The powered pointwise limit is itself a characteristic function. -/
private theorem cfpPowerLimit_limitIsCFP
    {φs : ℕ → ℝ → ℂ} {φ : ℝ → ℂ}
    (hφs : ∀ n : ℕ, IsCFP (φs n))
    (hpow : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ φs n t ^ n) atTop (𝓝 (φ t)))
    (hφ0 : ContinuousAt φ 0) :
    IsCFP φ := by
  classical
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦ Classical.choose (hφs n)
  have hμs :
      ∀ n : ℕ, charFun (μs n : Measure ℝ) = φs n := by
    intro n
    exact Classical.choose_spec (hφs n)
  let νs : ℕ → ProbabilityMeasure ℝ := fun n ↦ μs n ^ n
  have hνs_apply :
      ∀ n : ℕ, ∀ t : ℝ, charFun (νs n : Measure ℝ) t = φs n t ^ n := by
    intro n t
    calc
      charFun (νs n : Measure ℝ) t = charFun (μs n : Measure ℝ) t ^ n := by
        simpa [νs] using
          congrArg (fun f : ℝ → ℂ ↦ f t) (ProbabilityMeasure.charFun_pow (μs n) n)
      _ = φs n t ^ n := by rw [hμs n]
  let Ps : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) := fun n ↦ pushRealToEuclidean1 (νs n)
  have hcharE1 :
      ∀ x : EuclideanSpace ℝ (Fin 1),
        Tendsto (fun n ↦ charFun (Ps n : Measure (EuclideanSpace ℝ (Fin 1))) x) atTop (𝓝 (φ (euclidean1ToReal x))) := by
    intro x
    have hcharReal := hpow (euclidean1ToReal x)
    have hrewrite :
        (fun n ↦ charFun (Ps n : Measure (EuclideanSpace ℝ (Fin 1))) x) =
          fun n : ℕ ↦ φs n (euclidean1ToReal x) ^ n := by
      funext n
      calc
        charFun (Ps n : Measure (EuclideanSpace ℝ (Fin 1))) x = charFun (νs n : Measure ℝ) (euclidean1ToReal x) := by
          simpa [Ps] using charFun_map_realToEuclidean1 (μ := νs n) x
        _ = φs n (euclidean1ToReal x) ^ n := by rw [hνs_apply n]
    rw [hrewrite]
    exact hcharReal
  have hφE0 :
      PartiallyContinuousAtZero (fun x : EuclideanSpace ℝ (Fin 1) ↦ φ (euclidean1ToReal x)) :=
    partiallyContinuousAtZero_comp_euclidean1ToReal hφ0
  rcases exists_probabilityMeasure_of_tendsto_charFun (d := 1) Ps hcharE1 hφE0 with
    ⟨Q, hQchar, _⟩
  refine ⟨Q.map measurable_euclidean1ToReal.aemeasurable, ?_⟩
  funext t
  -- Proof comment: read the unique coordinate of the limiting `ℝ¹` law to recover the real-line
  -- characteristic function `φ`.
  rw [charFun_map_euclidean1ToReal]
  simpa [realToEuclidean1, euclidean1ToReal] using hQchar (realToEuclidean1 t)

/-- The powered characteristic functions converge uniformly on compact
sets. -/
private theorem cfpPowerLimit_tendstoUniformlyOnCompact
    {φs : ℕ → ℝ → ℂ} {φ : ℝ → ℂ}
    (hφs : ∀ n : ℕ, IsCFP (φs n))
    (hpow : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ φs n t ^ n) atTop (𝓝 (φ t)))
    (hφ0 : ContinuousAt φ 0) :
    ∀ K : Set ℝ, IsCompact K →
      TendstoUniformlyOn (fun n s ↦ φs n s ^ n) φ atTop K := by
  classical
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦ Classical.choose (hφs n)
  have hμs :
      ∀ n : ℕ, charFun (μs n : Measure ℝ) = φs n := by
    intro n
    exact Classical.choose_spec (hφs n)
  let νs : ℕ → ProbabilityMeasure ℝ := fun n ↦ μs n ^ n
  have hνs_apply :
      ∀ n : ℕ, ∀ t : ℝ, charFun (νs n : Measure ℝ) t = φs n t ^ n := by
    intro n t
    calc
      charFun (νs n : Measure ℝ) t = charFun (μs n : Measure ℝ) t ^ n := by
        simpa [νs] using
          congrArg (fun f : ℝ → ℂ ↦ f t) (ProbabilityMeasure.charFun_pow (μs n) n)
      _ = φs n t ^ n := by rw [hμs n]
  rcases cfpPowerLimit_limitIsCFP hφs hpow hφ0 with ⟨P, hPchar⟩
  have hνtendsto : Tendsto νs atTop (𝓝 P) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 ?_
    intro t
    have hpowt := hpow t
    -- Proof comment: once the weak limit is identified by its characteristic function, Lévy's
    -- convergence criterion turns the powered pointwise limit into weak convergence.
    simpa [hνs_apply, hPchar] using hpowt
  intro K hK
  -- Proof comment: weak convergence of the powered witness laws upgrades their characteristic
  -- functions to compact-uniform convergence.
  simpa [hνs_apply, hPchar] using
    (MeasureTheory.ProbabilityMeasure.charFun_tendstoUniformlyOn_of_tendsto_real (ρ := P) hνtendsto) K hK

/-- Near the origin, the powered-limit hypothesis yields a uniform bound
on the first-order modulus defect of the roots. -/
private theorem cfpPowerLimit_localModulusDefectBound
    {φs : ℕ → ℝ → ℂ} {φ : ℝ → ℂ}
    (hφs : ∀ n : ℕ, IsCFP (φs n))
    (hpow : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ φs n t ^ n) atTop (𝓝 (φ t)))
    (hφ0 : ContinuousAt φ 0) :
    ∃ ε > 0, ∃ C > 0, ∀ n : ℕ+, ∀ s ∈ Set.Icc (-ε) ε,
      (n : ℝ) * (1 - ‖φs n s‖ ^ 2) ≤ C := by
  have hφone : φ 0 = 1 := by
    have hpow0 :
        Tendsto (fun n : ℕ ↦ (1 : ℂ)) atTop (𝓝 (φ 0)) := by
      refine Tendsto.congr' ?_ (hpow 0)
      exact Filter.Eventually.of_forall fun n ↦ by
        simp [(hφs n).zero_eq_one]
    exact tendsto_nhds_unique hpow0 tendsto_const_nhds
  have hnear :
      {s : ℝ | φ s ∈ Metric.ball (φ 0) ((1 / 2 : ℝ))} ∈ 𝓝 (0 : ℝ) :=
    hφ0.tendsto.eventually (Metric.ball_mem_nhds (φ 0) (by norm_num))
  rcases Metric.mem_nhds_iff.mp hnear with ⟨δ, hδpos, hδsubset⟩
  let ε : ℝ := δ / 2
  have hεpos : 0 < ε := by
    dsimp [ε]
    linarith
  have hεlt : ε < δ := by
    dsimp [ε]
    linarith
  have hsmall :
      ∀ s ∈ Set.Icc (-ε) ε, (1 / 2 : ℝ) < ‖φ s‖ := by
    intro s hs
    have hsabs : |s| ≤ ε := by
      exact abs_le.mpr ⟨hs.1, hs.2⟩
    have hsball : s ∈ Metric.ball (0 : ℝ) δ := by
      change dist s 0 < δ
      simpa [Real.dist_eq] using lt_of_le_of_lt hsabs hεlt
    have hclose : ‖φ s - 1‖ < (1 / 2 : ℝ) := by
      have hsballφ : φ s ∈ Metric.ball (φ 0) ((1 / 2 : ℝ)) := hδsubset hsball
      simpa [Metric.mem_ball, dist_eq_norm, hφone] using hsballφ
    have hone_le : (1 : ℝ) ≤ ‖1 - φ s‖ + ‖φ s‖ := by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
        (norm_add_le (1 - φ s) (φ s))
    have hclose' : ‖1 - φ s‖ < (1 / 2 : ℝ) := by
      simpa [norm_sub_rev] using hclose
    nlinarith
  have huni :=
    cfpPowerLimit_tendstoUniformlyOnCompact hφs hpow hφ0 (Set.Icc (-ε) ε) isCompact_Icc
  rw [Metric.tendstoUniformlyOn_iff] at huni
  have hcloseEventually :
      ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc (-ε) ε,
        dist (φs n s ^ n) (φ s) < (1 / 4 : ℝ) := by
    simpa [ε, dist_comm] using huni (1 / 4) (by norm_num)
  rcases Filter.eventually_atTop.1 hcloseEventually with ⟨N, hN⟩
  let C : ℝ := max (N : ℝ) (-Real.log (1 / 16 : ℝ))
  have hCpos : 0 < C := by
    have hlogPos : 0 < -Real.log (1 / 16 : ℝ) := by
      exact neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
    exact lt_of_lt_of_le hlogPos (le_max_right _ _)
  refine ⟨ε, hεpos, C, hCpos, ?_⟩
  intro n s hs
  by_cases hlarge : N ≤ (n : ℕ)
  · have hclose := hN (n : ℕ) hlarge s hs
    have hpowLower : (1 / 4 : ℝ) < ‖φs n s ^ (n : ℕ)‖ := by
      have hone_le :
          ‖φ s‖ ≤ ‖φ s - φs n s ^ (n : ℕ)‖ + ‖φs n s ^ (n : ℕ)‖ := by
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
          (norm_add_le (φ s - φs n s ^ (n : ℕ)) (φs n s ^ (n : ℕ)))
      have hclose' : ‖φ s - φs n s ^ (n : ℕ)‖ < (1 / 4 : ℝ) := by
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hclose
      have hφlower : (1 / 2 : ℝ) < ‖φ s‖ := hsmall s hs
      nlinarith
    have hpowSq_ge : (1 / 16 : ℝ) ≤ (‖φs n s‖ ^ 2) ^ (n : ℕ) := by
      have hsq : (1 / 16 : ℝ) < ‖φs n s ^ (n : ℕ)‖ ^ 2 := by
        nlinarith [hpowLower, sq_nonneg ‖φs n s ^ (n : ℕ)‖]
      calc
        (1 / 16 : ℝ) ≤ ‖φs n s ^ (n : ℕ)‖ ^ 2 := le_of_lt hsq
        _ = (‖φs n s‖ ^ 2) ^ (n : ℕ) := by
            calc
              ‖φs n s ^ (n : ℕ)‖ ^ 2 = (‖φs n s‖ ^ (n : ℕ)) ^ 2 := by rw [norm_pow]
              _ = ‖φs n s‖ ^ ((n : ℕ) * 2) := by rw [pow_mul]
              _ = ‖φs n s‖ ^ (2 * (n : ℕ)) := by rw [Nat.mul_comm]
              _ = (‖φs n s‖ ^ 2) ^ (n : ℕ) := by rw [pow_mul]
    -- Proof comment: on the small interval, compact-uniform convergence of the powered sequence
    -- forces the powered modulus away from `0`, which bounds the first-order defect.
    calc
      (n : ℝ) * (1 - ‖φs n s‖ ^ 2) ≤ -Real.log (1 / 16 : ℝ) := by
        exact Real.nat_mul_one_sub_le_neg_log_of_le_pow (by positivity) (by norm_num) hpowSq_ge
      _ ≤ C := le_max_right _ _
  · have hnle : (n : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hlarge))
    have htriv :
        (n : ℝ) * (1 - ‖φs n s‖ ^ 2) ≤ (n : ℝ) := by
      have hnormSq_le_one : ‖φs n s‖ ^ 2 ≤ 1 := by
        have hnorm_le_one : ‖φs n s‖ ≤ 1 := (hφs n).norm_le_one s
        have hnorm_nonneg : 0 ≤ ‖φs n s‖ := norm_nonneg _
        nlinarith [sq_nonneg (1 - ‖φs n s‖), hnorm_nonneg, hnorm_le_one]
      nlinarith
    calc
      (n : ℝ) * (1 - ‖φs n s‖ ^ 2) ≤ (n : ℝ) := htriv
      _ ≤ N := hnle
      _ ≤ C := le_max_left _ _

/-- A pointwise limit of the `n`th powers of real characteristic functions is nonvanishing
if it is continuous at the origin. -/
theorem cfp_power_limit_ne_zero
    {φs : ℕ → ℝ → ℂ} {φ : ℝ → ℂ}
    (hφs : ∀ n : ℕ, IsCFP (φs n))
    (hpow : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ φs n t ^ n) atTop (𝓝 (φ t)))
    (hφ0 : ContinuousAt φ 0) :
    ∀ t : ℝ, φ t ≠ 0 := by
  rcases cfpPowerLimit_localModulusDefectBound hφs hpow hφ0 with
    ⟨ε, hεpos, C, hCpos, hlocal⟩
  have hdyadic :
      ∀ k : ℕ, ∀ n : ℕ+, ∀ s ∈ Set.Icc (-((2 ^ k : ℝ) * ε)) ((2 ^ k : ℝ) * ε),
        (n : ℝ) * (1 - ‖φs n s‖ ^ 2) ≤ (4 ^ k : ℝ) * C := by
    intro k
    induction k with
    | zero =>
        intro n s hs
        simpa using hlocal n s (by simpa using hs)
    | succ k ih =>
        intro n s hs
        let u : ℝ := s / 2
        have hs_two : 2 * u = s := by
          dsimp [u]
          ring_nf
        have hpow2 : ((2 ^ (k + 1) : ℝ) * ε) = 2 * ((2 ^ k : ℝ) * ε) := by
          simp [pow_succ, mul_left_comm, mul_comm]
        have hu :
            u ∈ Set.Icc (-((2 ^ k : ℝ) * ε)) ((2 ^ k : ℝ) * ε) := by
          rw [hpow2] at hs
          constructor
          · have hsleft := hs.1
            dsimp [u]
            nlinarith
          · have hsright := hs.2
            dsimp [u]
            nlinarith
        have hdbl :
            1 - ‖φs n s‖ ^ 2 ≤ 4 * (1 - ‖φs n u‖ ^ 2) := by
          simpa only [hs_two] using (hφs n).one_sub_norm_sq_double_le u
        calc
          (n : ℝ) * (1 - ‖φs n s‖ ^ 2)
              ≤ (n : ℝ) * (4 * (1 - ‖φs n u‖ ^ 2)) := by
                  have hn_nonneg : 0 ≤ (n : ℝ) := by positivity
                  gcongr
          _ = 4 * ((n : ℝ) * (1 - ‖φs n u‖ ^ 2)) := by ring
          _ ≤ 4 * ((4 ^ k : ℝ) * C) := by
                have huBound := ih n u hu
                nlinarith
          _ = (4 ^ (k + 1) : ℝ) * C := by
                simp [pow_succ, mul_left_comm, mul_comm]
  intro t
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (|t| / ε) (show (1 : ℝ) < 2 by norm_num)
  have htk : |t| ≤ (2 ^ k : ℝ) * ε := by
    have hk' : |t| / ε < (2 ^ k : ℝ) := by simpa using hk
    have := (div_lt_iff₀ hεpos).mp hk'
    exact le_of_lt (by simpa [mul_comm] using this)
  have htIcc : t ∈ Set.Icc (-((2 ^ k : ℝ) * ε)) ((2 ^ k : ℝ) * ε) := by
    simpa [abs_le] using htk
  have hbound_t :
      ∀ n : ℕ+, (n : ℝ) * (1 - ‖φs n t‖ ^ 2) ≤ (4 ^ k : ℝ) * C := by
    intro n
    exact hdyadic k n t htIcc
  obtain ⟨c, hcpos, hcEventually⟩ :=
    Real.exists_pos_eventually_le_pnat_pow_of_mul_one_sub_le
      (C := (4 ^ k : ℝ) * C) hbound_t
  have hpowSqNat :
      Tendsto (fun n : ℕ ↦ ‖φs n t ^ n‖ ^ 2) atTop (𝓝 (‖φ t‖ ^ 2)) := by
    have hnorm : Tendsto (fun n : ℕ ↦ ‖φs n t ^ n‖) atTop (𝓝 ‖φ t‖) := (hpow t).norm
    simpa [pow_two] using hnorm.mul hnorm
  have hpowSq :
      Tendsto (fun n : ℕ+ ↦ ‖φs n t ^ (n : ℕ)‖ ^ 2) atTop (𝓝 (‖φ t‖ ^ 2)) := by
    exact hpowSqNat.comp tendsto_PNat_val_atTop_atTop
  have hpowEventually :
      ∀ᶠ n : ℕ+ in atTop, c ≤ ‖φs n t ^ (n : ℕ)‖ ^ 2 := by
    filter_upwards [hcEventually] with n hn
    have hpowSqEq :
        (‖φs n t‖ ^ 2) ^ (n : ℕ) = ‖φs n t ^ (n : ℕ)‖ ^ 2 := by
      calc
        (‖φs n t‖ ^ 2) ^ (n : ℕ) = ‖φs n t‖ ^ (2 * (n : ℕ)) := by rw [pow_mul]
        _ = ‖φs n t‖ ^ ((n : ℕ) * 2) := by rw [Nat.mul_comm]
        _ = (‖φs n t‖ ^ (n : ℕ)) ^ 2 := by rw [pow_mul]
        _ = ‖φs n t ^ (n : ℕ)‖ ^ 2 := by rw [norm_pow]
    simpa [hpowSqEq] using hn
  -- Proof comment: a positive eventual lower bound on the powered norms is incompatible with a
  -- zero limit, so the powered pointwise limit must stay away from `0`.
  exact fun hzero ↦ by
    have htoZero :
        Tendsto (fun n : ℕ+ ↦ ‖φs n t ^ (n : ℕ)‖ ^ 2) atTop (𝓝 0) := by
      simpa [hzero] using hpowSq
    have hsmallEventually :
        ∀ᶠ n : ℕ+ in atTop, ‖φs n t ^ (n : ℕ)‖ ^ 2 < c := by
      simpa [Metric.mem_ball, Real.dist_eq] using htoZero.eventually (Metric.ball_mem_nhds 0 hcpos)
    rcases (hpowEventually.and hsmallEventually).exists with ⟨n, hnle, hnlt⟩
    exact not_lt_of_ge hnle hnlt

/-- On each compact segment `Set.uIcc 0 t`, the normalized powered
quotients `(φs n x)^n / φ x` converge uniformly to `1`. -/
private theorem segmentPowerQuotient_tendstoUniformlyOn_uIcc
    {φs : ℕ → ℝ → ℂ} {φ : ℝ → ℂ}
    (hφs : ∀ n : ℕ, IsCFP (φs n))
    (hpow : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ φs n t ^ n) atTop (𝓝 (φ t)))
    (hφ0 : ContinuousAt φ 0)
    (hφne : ∀ t : ℝ, φ t ≠ 0) :
    ∀ t : ℝ,
      TendstoUniformlyOn
        (fun n x ↦ (φs n x ^ n) / φ x)
        (fun _ ↦ (1 : ℂ))
        atTop
        (Set.uIcc (0 : ℝ) t) := by
  intro t
  let A : Set ℝ := Set.uIcc (0 : ℝ) t
  have hACompact : IsCompact A := isCompact_uIcc
  have hφcfp : IsCFP φ := cfpPowerLimit_limitIsCFP hφs hpow hφ0
  have hφcont : Continuous φ := hφcfp.continuous
  have hnum :
      TendstoUniformlyOn (fun n x ↦ φs n x ^ n) φ atTop A :=
    cfpPowerLimit_tendstoUniformlyOnCompact hφs hpow hφ0 A hACompact
  have hnumLoc :
      TendstoLocallyUniformlyOn (fun n x ↦ φs n x ^ n) φ atTop A :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hACompact).2 hnum
  have hdenLoc :
      TendstoLocallyUniformlyOn (fun _ : ℕ => fun x : ℝ ↦ φ x) φ atTop A := by
    intro u hu x hx
    refine ⟨A, self_mem_nhdsWithin, ?_⟩
    exact Filter.Eventually.of_forall fun n y hy ↦ refl_mem_uniformity hu
  have hquotLoc :
      TendstoLocallyUniformlyOn
        (fun n x ↦ (φs n x ^ n) / φ x)
        (fun x ↦ φ x / φ x)
        atTop
        A :=
    hnumLoc.div₀ hdenLoc hφcont.continuousOn hφcont.continuousOn fun x hx ↦ hφne x
  -- Proof comment: after dividing by the nonvanishing limit on the compact segment, locally
  -- uniform convergence upgrades back to uniform convergence and the quotient simplifies to `1`.
  simpa [A, hφne] using
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hACompact).1 hquotLoc

/-- At each segment endpoint, adding the principal logarithm of the powered quotient to the
normalized logarithmic lift converges to the lift. Eventually, exponentiating this sum divided
by the positive index recovers the exact root at that endpoint. -/
private theorem segmentPowerEndpointLog_tendstoOn_uIcc
    {φs : ℕ → ℝ → ℂ} {φ : ℝ → ℂ}
    (hφs : ∀ n : ℕ, IsCFP (φs n))
    (hpow : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ φs n t ^ n) atTop (𝓝 (φ t)))
    (hφ0 : ContinuousAt φ 0)
    (hφne : ∀ t : ℝ, φ t ≠ 0)
    {Ψ : C(ℝ, ℂ)}
    (hΨ0 : Ψ 0 = 0)
    (hΨexp : ∀ t : ℝ, Complex.exp (Ψ t) = φ t) :
    ∀ t : ℝ,
      Tendsto (fun n : ℕ ↦ Ψ t + Complex.log ((φs n t ^ n) / φ t)) atTop (𝓝 (Ψ t)) ∧
        ∀ᶠ n : ℕ in atTop,
          0 < n ∧
            φs n t = Complex.exp ((Ψ t + Complex.log ((φs n t ^ n) / φ t)) / (n : ℂ)) := by
  intro t
  let A : Set ℝ := Set.uIcc (0 : ℝ) t
  have hφcfp : IsCFP φ := cfpPowerLimit_limitIsCFP hφs hpow hφ0
  have hφcont : Continuous φ := hφcfp.continuous
  have hφzero : φ 0 = 1 := hφcfp.zero_eq_one
  have hquot :
      TendstoUniformlyOn
        (fun n x ↦ (φs n x ^ n) / φ x)
        (fun _ ↦ (1 : ℂ))
        atTop
        A :=
    segmentPowerQuotient_tendstoUniformlyOn_uIcc hφs hpow hφ0 hφne t
  rw [Metric.tendstoUniformlyOn_iff] at hquot
  have hslitEventually :
      ∀ᶠ n : ℕ in atTop, ∀ x : A, (φs n x ^ n) / φ x ∈ Complex.slitPlane := by
    have honeClose :
        ∀ᶠ n : ℕ in atTop, ∀ x ∈ A, dist ((φs n x ^ n) / φ x) (1 : ℂ) < 1 := by
      simpa [dist_comm] using hquot 1 zero_lt_one
    filter_upwards [honeClose] with n hn x
    have hnorm : ‖(φs n x ^ n) / φ x - 1‖ < 1 := by
      simpa [dist_eq_norm] using hn x x.2
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      Complex.mem_slitPlane_of_norm_lt_one (z := (φs n x ^ n) / φ x - 1) hnorm
  have hquotEndpoint :
      Tendsto (fun n : ℕ ↦ (φs n t ^ n) / φ t) atTop (𝓝 (1 : ℂ)) := by
    have hraw :
        Tendsto (fun n : ℕ ↦ (φs n t ^ n) / φ t) atTop (𝓝 (φ t / φ t)) := by
      exact (hpow t).div_const (φ t)
    simpa [hφne t] using hraw
  have hlogEndpoint :
      Tendsto (fun n : ℕ ↦ Complex.log ((φs n t ^ n) / φ t)) atTop (𝓝 0) := by
    simpa [Complex.log_one] using
      (Filter.Tendsto.clog hquotEndpoint (by simp : (1 : ℂ) ∈ Complex.slitPlane))
  have hendpoint :
      Tendsto (fun n : ℕ ↦ Ψ t + Complex.log ((φs n t ^ n) / φ t)) atTop (𝓝 (Ψ t)) := by
    -- Proof comment: the endpoint quotient tends to `1`, so its principal logarithm tends to `0`.
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ Ψ t) atTop (𝓝 (Ψ t))).add hlogEndpoint
  have hreprEventually :
      ∀ᶠ n : ℕ in atTop,
        0 < n ∧
          φs n t = Complex.exp ((Ψ t + Complex.log ((φs n t ^ n) / φ t)) / (n : ℂ)) := by
    filter_upwards [Filter.eventually_gt_atTop 0, hslitEventually] with n hnpos hslit
    let m : ℕ+ := ⟨n, hnpos⟩
    have hQcont : Continuous fun x : A ↦ (φs n x ^ n) / φ x := by
      have hnum : Continuous fun x : A ↦ φs n x ^ n := by
        exact ((hφs n).continuous.comp continuous_subtype_val).pow n
      have hden : Continuous fun x : A ↦ φ x := by
        exact hφcont.comp continuous_subtype_val
      exact hnum.div hden fun x ↦ hφne x
    let Q : C(A, ℂ) := ⟨fun x ↦ (φs n x ^ n) / φ x, hQcont⟩
    let L : C(A, ℂ) := ⟨fun x ↦ Complex.log (Q x), Q.continuous.clog hslit⟩
    let H : C(A, ℂ) := Ψ.restrict A + L
    have hH0 : H ⟨0, by simp [A]⟩ = 0 := by
      -- Proof comment: both the global lift and the quotient logarithm are normalized at the zero
      -- endpoint of the interval.
      simp [H, L, Q, A, hΨ0, hφzero, (hφs n).zero_eq_one]
    have hHexp : ∀ x, Complex.exp (H x) = φs n x ^ (m : ℕ) := by
      intro x
      have hQne : Q x ≠ 0 := Complex.slitPlane_ne_zero (hslit x)
      have hφx : φ x ≠ 0 := hφne x
      -- Proof comment: `H` adds the global logarithmic lift `Ψ` to the principal log of the
      -- quotient, so exponentiating `H` reconstructs the exact powered root datum.
      calc
        Complex.exp (H x) = Complex.exp (Ψ x + Complex.log (Q x)) := by
          simp [H, L]
        _ = Complex.exp (Ψ x) * Complex.exp (Complex.log (Q x)) := by
              rw [Complex.exp_add]
        _ = φ x * Q x := by
              rw [hΨexp x, Complex.exp_log hQne]
        _ = φ x * ((φs n x ^ n) / φ x) := by
              simp [Q]
        _ = φs n x ^ n := by
              field_simp [hφx]
        _ = φs n x ^ (m : ℕ) := by
              rfl
    have hA : IsPreconnected (Set.univ : Set A) :=
      (Subtype.preconnectedSpace (show IsPreconnected (Set.uIcc (0 : ℝ) t) from
        isPreconnected_uIcc)).isPreconnected_univ
    have hrepr := Complex.eq_exp_div_of_pow_eq_exp hA (n := m)
      (F := fun x : A ↦ φs n x) ((hφs n).continuous.comp continuous_subtype_val)
      H.continuous ⟨0, by simp [A]⟩ (hφs n).zero_eq_one hH0 hHexp ⟨t, by simp [A]⟩
    refine ⟨hnpos, ?_⟩
    -- Proof comment: evaluate the normalized root identity at the endpoint `t`.
    simpa [A, H, L, Q, m] using hrepr
  exact ⟨hendpoint, hreprEventually⟩

/-- Once the powered limit is written as `exp ∘ Ψ`, the quotient-log
endpoint formula reduces the forward implication to the elementary exponential asymptotic. -/
private theorem linearizedLimit_of_powerLimit_and_continuousExpLift
    {φs : ℕ → ℝ → ℂ} {φ : ℝ → ℂ}
    (hφs : ∀ n : ℕ, IsCFP (φs n))
    (hpow : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ φs n t ^ n) atTop (𝓝 (φ t)))
    (hφ0 : ContinuousAt φ 0)
    {Ψ : C(ℝ, ℂ)}
    (hΨ0 : Ψ 0 = 0)
    (hΨexp : ∀ t : ℝ, Complex.exp (Ψ t) = φ t) :
    ∀ t : ℝ, Tendsto (fun n : ℕ ↦ (n : ℂ) * (φs n t - 1)) atTop (𝓝 (Ψ t)) := by
  have hφne : ∀ t : ℝ, φ t ≠ 0 := cfp_power_limit_ne_zero hφs hpow hφ0
  intro t
  rcases segmentPowerEndpointLog_tendstoOn_uIcc hφs hpow hφ0 hφne hΨ0 hΨexp t with
    ⟨ha, hreprEventually⟩
  have hscaled :
      Tendsto
        (fun n : ℕ ↦
          (n : ℂ) *
            (Complex.exp ((Ψ t + Complex.log ((φs n t ^ n) / φ t)) / (n : ℂ)) - 1))
        atTop
        (𝓝 (Ψ t)) :=
    Complex.tendsto_nat_mul_exp_div_sub_one ha
  have hEventuallyEq :
      ∀ᶠ n : ℕ in atTop,
        (n : ℂ) *
            (Complex.exp ((Ψ t + Complex.log ((φs n t ^ n) / φ t)) / (n : ℂ)) - 1) =
          (n : ℂ) * (φs n t - 1) := by
    filter_upwards [hreprEventually] with n hn
    rcases hn with ⟨_, hrepr⟩
    exact congrArg (fun z : ℂ ↦ (n : ℂ) * (z - 1)) hrepr.symm
  -- Proof comment: on the eventual tail where the exact endpoint representation holds, the
  -- sequence matches the exponential model handled by `Complex.tendsto_nat_mul_exp_div_sub_one`.
  exact Tendsto.congr' hEventuallyEq hscaled

/-- For a sequence of real characteristic functions, the `n`th powers converge pointwise
to a function continuous at zero if and only if the increments from `1`, scaled by `n`,
converge pointwise to a function continuous at zero. -/
theorem cfp_power_limit_iff_linearized_limit
    {φs : ℕ → ℝ → ℂ}
    (hφs : ∀ n : ℕ, IsCFP (φs n)) :
    (∃ φ : ℝ → ℂ,
      (∀ t : ℝ, Tendsto (fun n : ℕ ↦ φs n t ^ n) atTop (𝓝 (φ t))) ∧
        ContinuousAt φ 0) ↔
      ∃ ψ : ℝ → ℂ,
        (∀ t : ℝ, Tendsto (fun n : ℕ ↦ (n : ℂ) * (φs n t - 1)) atTop (𝓝 (ψ t))) ∧
          ContinuousAt ψ 0 := by
  constructor
  · rintro ⟨φ, hpow, hφ0⟩
    have hφcfp : IsCFP φ := cfpPowerLimit_limitIsCFP hφs hpow hφ0
    have hφcont : Continuous φ := hφcfp.continuous
    have hφzero : φ 0 = 1 := hφcfp.zero_eq_one
    have hφne : ∀ t : ℝ, φ t ≠ 0 := cfp_power_limit_ne_zero hφs hpow hφ0
    obtain ⟨Ψ, hΨ, _⟩ :=
      Complex.existsUnique_continuous_log_lift hφcont hφne 0 0 (by simpa using hφzero.symm)
    rcases hΨ with ⟨hΨ0, hΨexp⟩
    refine ⟨fun t : ℝ ↦ Ψ t, ?_, ?_⟩
    · -- On each segment from zero to `t`, the quotient logarithm relates the exact roots
      -- to the global lift `Ψ`. The first-order exponential limit gives the scaled increments.
      exact linearizedLimit_of_powerLimit_and_continuousExpLift hφs hpow hφ0 hΨ0 hΨexp
    · -- Proof comment: the logarithmic lift is continuous, so its underlying function is
      -- continuous at `0`.
      simpa using Ψ.continuous.continuousAt
  · rintro ⟨ψ, hlin, hψ0⟩
    refine ⟨fun t : ℝ ↦ Complex.exp (ψ t), ?_, ?_⟩
    · intro t
      -- Proof comment: the scalar limit `(1 + g_n)^n → exp` upgrades the linearized hypothesis
      -- to the powered limit.
      simpa using
        Complex.tendsto_one_add_pow_exp_of_tendsto (g := fun n ↦ φs n t - 1) (hlin t)
    · -- Proof comment: continuity at `0` is preserved by composition with `Complex.exp`.
      exact Complex.continuous_exp.continuousAt.comp hψ0

/-- If the powers and scaled increments of the same sequence of real characteristic functions
converge pointwise, and the power limit is continuous at zero, then the power limit is the
pointwise exponential of the scaled-increment limit. -/
theorem cfp_power_limit_eq_cexp_linearized_limit
    {φs : ℕ → ℝ → ℂ} {φ ψ : ℝ → ℂ}
    (hφs : ∀ n : ℕ, IsCFP (φs n))
    (hpow : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ φs n t ^ n) atTop (𝓝 (φ t)))
    (hφ0 : ContinuousAt φ 0)
    (hlin : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ (n : ℂ) * (φs n t - 1)) atTop (𝓝 (ψ t))) :
    φ = fun t : ℝ ↦ Complex.exp (ψ t) := by
  let _ := hφs
  let _ := hφ0
  funext t
  have hpowExp :
      Tendsto (fun n : ℕ ↦ φs n t ^ n) atTop (𝓝 (Complex.exp (ψ t))) := by
    simpa using
      Complex.tendsto_one_add_pow_exp_of_tendsto (g := fun n ↦ φs n t - 1) (hlin t)
  -- Proof comment: the powered sequence has both limits, so uniqueness identifies them.
  exact tendsto_nhds_unique (hpow t) hpowExp

/-- If the increments `n * (φs n t - 1)` of real characteristic functions converge pointwise to
`ψ` and `ψ` is continuous at zero, then `t ↦ exp (r * ψ t)` is a characteristic function for
every positive real rate `r`. -/
theorem isCFP_exp_smul_of_linearized_limit
    {φs : ℕ → ℝ → ℂ} {ψ : ℝ → ℂ} {r : ℝ}
    (hcfp : ∀ n : ℕ, IsCFP (φs n))
    (hlin : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ (n : ℂ) * (φs n t - 1)) atTop (𝓝 (ψ t)))
    (hψ_cont : ContinuousAt ψ 0)
    (hr : 0 < r) :
    IsCFP (fun t ↦ Complex.exp ((r : ℂ) * ψ t)) := by
  rcases existsEuclidean1ProbabilityMeasure_of_linearizedLimit hcfp hlin hψ_cont hr.le with
    ⟨Q, hQchar⟩
  refine ⟨Q.map measurable_euclidean1ToReal.aemeasurable, ?_⟩
  funext t
  -- Proof comment: read the unique coordinate of the limiting law on `ℝ¹`.
  rw [charFun_map_euclidean1ToReal]
  simpa [realToEuclidean1, euclidean1ToReal] using hQchar (realToEuclidean1 t)

/-- If the scaled increments of real characteristic functions converge pointwise to `ψ`
and `ψ` is continuous at zero, then `t ↦ exp (ψ t)` is a characteristic function. -/
theorem isCFP_exp_of_linearized_limit
    {φs : ℕ → ℝ → ℂ} {ψ : ℝ → ℂ}
    (hφs : ∀ n : ℕ, IsCFP (φs n))
    (hlin : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ (n : ℂ) * (φs n t - 1)) atTop (𝓝 (ψ t)))
    (hψ0 : ContinuousAt ψ 0) :
    IsCFP (fun t : ℝ ↦ Complex.exp (ψ t)) := by
  simpa using isCFP_exp_smul_of_linearized_limit hφs hlin hψ0 (r := 1) zero_lt_one

/-- Scaling a complex exponent by the reciprocal of a positive integer `n` gives an
exponential whose `n`th power is the original exponential. -/
private theorem complexExp_invPNat_mul_pow (n : ℕ+) (z : ℂ) :
    (Complex.exp (((1 / (n : ℝ)) : ℂ) * z)) ^ (n : ℕ) = Complex.exp z := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  have hreal : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [hn0]
  have hcoeff : (n : ℂ) * ((1 / (n : ℝ)) : ℂ) = 1 := by exact_mod_cast hreal
  rw [← Complex.exp_nat_mul, ← mul_assoc, hcoeff, one_mul]

/-- If the scaled increments of real characteristic functions converge pointwise to `ψ`
and `ψ` is continuous at zero, then `t ↦ exp (ψ t)` is infinitely divisible. For each
positive integer `n`, the characteristic function `t ↦ exp (ψ t / n)` is an exact root. -/
theorem isInfinitelyDivisibleCFP_exp_of_linearized_limit
    {φs : ℕ → ℝ → ℂ} {ψ : ℝ → ℂ}
    (hcfp : ∀ n : ℕ, IsCFP (φs n))
    (hlin : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ (n : ℂ) * (φs n t - 1)) atTop (𝓝 (ψ t)))
    (hψ_cont : ContinuousAt ψ 0) :
    IsInfinitelyDivisibleCFP (fun t ↦ Complex.exp (ψ t)) := by
  refine isInfinitelyDivisibleCFP_of_pow_eq
    (φs := fun n t ↦ Complex.exp (((1 / (n : ℝ)) : ℂ) * ψ t)) ?_ ?_
  · intro n
    have hr : 0 < 1 / (n : ℝ) := one_div_pos.mpr (by exact_mod_cast n.pos)
    simpa using isCFP_exp_smul_of_linearized_limit hcfp hlin hψ_cont hr
  · intro n t
    exact complexExp_invPNat_mul_pow n (ψ t)

/-- If the powers and scaled increments of the same real characteristic-function sequence
converge pointwise to limits continuous at zero, then the power limit is a characteristic
function. -/
theorem isCFP_power_limit_of_linearized_limit
    {φs : ℕ → ℝ → ℂ} {φ ψ : ℝ → ℂ}
    (hφs : ∀ n : ℕ, IsCFP (φs n))
    (hpow : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ φs n t ^ n) atTop (𝓝 (φ t)))
    (hφ0 : ContinuousAt φ 0)
    (hlin : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ (n : ℂ) * (φs n t - 1)) atTop (𝓝 (ψ t)))
    (hψ0 : ContinuousAt ψ 0) :
    IsCFP φ := by
  have hEq :
      φ = fun t : ℝ ↦ Complex.exp (ψ t) :=
    cfp_power_limit_eq_cexp_linearized_limit hφs hpow hφ0 hlin
  rw [hEq]
  -- Proof comment: the linearized-limit theorem already constructs the exponential limit as a
  -- characteristic function.
  exact isCFP_exp_of_linearized_limit hφs hlin hψ0

/-- If the `n`th powers of a sequence of characteristic functions indexed by positive integers
converge pointwise to `φ`, there is a sequence indexed by natural numbers with the same pointwise
power limit. The index is the exponent in both sequences, and every term of the new sequence,
including its term at zero, is a characteristic function. -/
theorem exists_nat_cfp_power_approximation
    {φ : ℝ → ℂ} {φs : ℕ+ → ℝ → ℂ}
    (hφs : ∀ n : ℕ+, IsCFP (φs n))
    (hpow : ∀ t, Tendsto (fun n : ℕ+ ↦ (φs n t) ^ (n : ℕ)) atTop (𝓝 (φ t))) :
    ∃ ψs : ℕ → ℝ → ℂ,
      (∀ n : ℕ, IsCFP (ψs n)) ∧
        ∀ t, Tendsto (fun n : ℕ ↦ (ψs n t) ^ n) atTop (𝓝 (φ t)) := by
  have hreindex {β : Type} {f : ℕ+ → β} {l : Filter β} :
      Tendsto f atTop l ↔ Tendsto (fun n : ℕ ↦ f (Nat.succPNat n)) atTop l := by
    have hmap := Filter.tendsto_map'_iff
      (f := f) (g := OrderIso.pnatIsoNat.symm) (x := atTop) (y := l)
    rw [OrderIso.pnatIsoNat.symm.map_atTop] at hmap
    simpa only [OrderIso.pnatIsoNat_symm_apply, Function.comp_def] using hmap
  let ψs : ℕ → ℝ → ℂ := fun n ↦ φs (Nat.toPNat' n)
  refine ⟨ψs, ?_, ?_⟩
  · intro n
    -- Proof comment: the reindexing keeps the same positive-index witness at every nat index.
    simpa [ψs] using hφs (Nat.toPNat' n)
  · intro t
    have hshiftPNat :
        Tendsto
          (fun n : ℕ ↦ (φs (Nat.succPNat n) t) ^ ((Nat.succPNat n : ℕ+) : ℕ))
          atTop
          (𝓝 (φ t)) :=
      hreindex.1 (hpow t)
    have hshiftNat :
        Tendsto (fun n : ℕ ↦ (ψs (n + 1) t) ^ (n + 1)) atTop (𝓝 (φ t)) := by
      -- Proof comment: after shifting by one, `Nat.toPNat'` becomes exactly `Nat.succPNat`.
      have hindex (n : ℕ) : Nat.toPNat' (n + 1) = Nat.succPNat n := by
        apply PNat.eq
        rw [PNat.toPNat'_coe (Nat.succ_pos n), Nat.succPNat_coe]
      simpa only [ψs, hindex, Nat.succPNat_coe] using hshiftPNat
    -- Proof comment: a finite shift of a nat-indexed sequence does not change its `atTop` limit.
    exact (Filter.tendsto_add_atTop_iff_nat 1).1 hshiftNat

/-- A complex-valued function on `ℝ` that is continuous at `0` is an infinitely
divisible characteristic function if and only if there is a sequence of characteristic functions of
probability laws on `ℝ`, indexed by positive integers, whose `n`th pointwise powers converge to
`φ`. -/
theorem isInfinitelyDivisibleCFP_iff_exists_charFun_pow_tendsto
    {φ : ℝ → ℂ} (hφ : ContinuousAt φ 0) :
    IsInfinitelyDivisibleCFP φ ↔
      ∃ φs : ℕ+ → ℝ → ℂ,
        (∀ n : ℕ+, IsCFP (φs n)) ∧
          ∀ t, Tendsto (fun n : ℕ+ ↦ (φs n t) ^ (n : ℕ)) atTop (𝓝 (φ t)) := by
  constructor
  · intro hdiv
    classical
    let φs : ℕ+ → ℝ → ℂ := fun n ↦ Classical.choose (hdiv n)
    refine ⟨φs, ?_, ?_⟩
    · intro n
      -- Proof comment: each chosen exact root is a characteristic function by construction.
      exact (Classical.choose_spec (hdiv n)).1
    · intro t
      have hconst : (fun n : ℕ+ ↦ (φs n t) ^ (n : ℕ)) = fun _ : ℕ+ ↦ φ t := by
        funext n
        -- Proof comment: the positive-integer root identity identifies every term with `φ t`.
        simpa [φs] using congrArg (fun f : ℝ → ℂ ↦ f t) (Classical.choose_spec (hdiv n)).2.symm
      -- Proof comment: once the powered sequence is pointwise constant, convergence is trivial.
      rw [hconst]
      exact tendsto_const_nhds
  · rintro ⟨φs, hφs, hpow⟩
    rcases exists_nat_cfp_power_approximation hφs hpow with ⟨ψs, hψs, hpowNat⟩
    rcases
        (cfp_power_limit_iff_linearized_limit (φs := ψs) (hφs := hψs)).1
          ⟨φ, hpowNat, hφ⟩ with
      ⟨ψ, hlin, hψ0⟩
    have hφexp : φ = fun t : ℝ ↦ Complex.exp (ψ t) :=
      cfp_power_limit_eq_cexp_linearized_limit
        (φs := ψs) (φ := φ) (ψ := ψ) (hφs := hψs)
        (hpow := hpowNat) (hφ0 := hφ) (hlin := hlin)
    have hdivExp : IsInfinitelyDivisibleCFP (fun t : ℝ ↦ Complex.exp (ψ t)) :=
      isInfinitelyDivisibleCFP_exp_of_linearized_limit
        (φs := ψs) (ψ := ψ) hψs hlin hψ0
    -- The scaled-increment limit identifies the original limit with this exponential CFP.
    simpa [hφexp] using hdivExp

namespace MeasureTheory.ProbabilityMeasure

/-- Reindexing a positive-natural sequence along `Nat.succPNat` preserves convergence
from `atTop` to any target filter. -/
private theorem tendsto_pnat_atTop_iff_succPNat {β : Type*} [TopologicalSpace β]
    {f : ℕ+ → β} {l : Filter β} :
    Tendsto f atTop l ↔ Tendsto (fun n : ℕ ↦ f (Nat.succPNat n)) atTop l := by
  have hmap := Filter.tendsto_map'_iff
    (f := f) (g := OrderIso.pnatIsoNat.symm) (x := atTop) (y := l)
  rw [OrderIso.pnatIsoNat.symm.map_atTop] at hmap
  simpa only [OrderIso.pnatIsoNat_symm_apply, Function.comp_def] using hmap

/-- A real probability law is infinitely divisible if its characteristic function is
infinitely divisible in the characteristic-function sense. -/
private theorem isInfinitelyDivisible_of_charFun_isInfinitelyDivisibleCFP
    {μ : ProbabilityMeasure ℝ}
    (hμ : IsInfinitelyDivisibleCFP (charFun (μ : Measure ℝ))) :
    IsInfinitelyDivisible μ := by
  obtain ⟨ν, hchar, hν⟩ := hμ.exists_probabilityMeasure
  have hνμ : ν = μ := ProbabilityMeasure.toMeasure_injective (Measure.ext_of_charFun hchar)
  exact hνμ ▸ hν

/-- Under weak convergence of `μs` to `μ`, the powered characteristic functions of the
exact positive-index convolution roots of `μs` converge pointwise to the characteristic
function of `μ`. -/
private theorem rootCharPow_tendsto_charFun
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (ρ : ℕ+ → ProbabilityMeasure ℝ)
    (hρpow : ∀ n : ℕ+, ρ n ^ (n : ℕ) = μs n.natPred)
    (hμ : Tendsto μs atTop (𝓝 μ)) :
    ∀ t : ℝ,
      Tendsto (fun n : ℕ+ ↦ charFun (ρ n : Measure ℝ) t ^ (n : ℕ)) atTop
        (𝓝 (charFun (μ : Measure ℝ) t)) := by
  intro t
  rw [tendsto_pnat_atTop_iff_succPNat]
  have hchar :
      Tendsto (fun n : ℕ ↦ charFun (μs n : Measure ℝ) t) atTop
        (𝓝 (charFun (μ : Measure ℝ) t)) := by
    simpa using (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hμ t)
  let g : ℕ → ℂ := fun n ↦ charFun (ρ (Nat.succPNat n) : Measure ℝ) t ^ ((Nat.succPNat n : ℕ+) : ℕ)
  have hg : g = fun n : ℕ ↦ charFun (μs n : Measure ℝ) t := by
    funext n
    -- Proof comment: rewrite the powered root characteristic function through the exact root
    -- identity `ρ (n + 1)^ (n + 1) = μs n`.
    calc
      g n
          = charFun ((ρ (Nat.succPNat n) ^ ((Nat.succPNat n : ℕ+) : ℕ) :
              ProbabilityMeasure ℝ) : Measure ℝ) t := by
                symm
                simpa [g] using
                  congrArg (fun f : ℝ → ℂ ↦ f t)
                    (ProbabilityMeasure.charFun_pow (ρ (Nat.succPNat n))
                      (((Nat.succPNat n : ℕ+) : ℕ)))
      _ = charFun (μs n : Measure ℝ) t := by
            simpa [Nat.natPred_succPNat] using
              congrArg (fun ν : ProbabilityMeasure ℝ ↦ charFun (ν : Measure ℝ) t)
                (hρpow (Nat.succPNat n))
  have hshift :
      (fun n : ℕ ↦ charFun (ρ (Nat.succPNat n) : Measure ℝ) t ^ ((Nat.succPNat n : ℕ+) : ℕ)) =
        fun n : ℕ ↦ charFun (μs n : Measure ℝ) t := by
    simpa [g] using hg
  -- Proof comment: rewrite the shifted `ℕ+`-indexed power sequence into the original
  -- characteristic-function sequence of `μs`.
  rw [hshift]
  exact hchar

/-- A weak limit of a sequence of infinitely divisible probability measures on `ℝ`
is infinitely divisible. -/
theorem isInfinitelyDivisible_of_tendsto
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμs : ∀ n : ℕ, IsInfinitelyDivisible (μs n)) (hμ : Tendsto μs atTop (𝓝 μ)) :
    IsInfinitelyDivisible μ := by
  classical
  let ρ : ℕ+ → ProbabilityMeasure ℝ := fun n ↦ Classical.choose ((hμs n.natPred).exists_root n)
  have hρpow : ∀ n : ℕ+, ρ n ^ (n : ℕ) = μs n.natPred := by
    intro n
    exact Classical.choose_spec ((hμs n.natPred).exists_root n)
  have hchar0 : ContinuousAt (charFun (μ : Measure ℝ)) 0 := by
    -- Proof comment: characteristic functions of probability measures are automatically
    -- continuous.
    exact (ProbabilityMeasure.isCFP_charFun μ).continuous.continuousAt
  have hcfp :
      IsInfinitelyDivisibleCFP (charFun (μ : Measure ℝ)) := by
    refine (isInfinitelyDivisibleCFP_iff_exists_charFun_pow_tendsto hchar0).2 ?_
    refine ⟨fun n ↦ charFun (ρ n : Measure ℝ), ?_, ?_⟩
    · intro n
      -- Proof comment: each chosen convolution root is itself a probability law, so its
      -- characteristic function is a CFP.
      simpa using ProbabilityMeasure.isCFP_charFun (ρ n)
    · -- Proof comment: the exact convolution-root identities turn weak convergence of `μs`
      -- into the required powered-characteristic-function convergence.
      exact rootCharPow_tendsto_charFun ρ hρpow hμ
  -- Proof comment: once the limiting characteristic function is infinitely divisible in the
  -- CFP sense, uniqueness of the realizing law gives infinite divisibility of `μ`.
  exact isInfinitelyDivisible_of_charFun_isInfinitelyDivisibleCFP hcfp

end MeasureTheory.ProbabilityMeasure
