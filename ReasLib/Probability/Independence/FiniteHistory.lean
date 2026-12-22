/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Notation
public import Mathlib.Probability.Independence.Kernel.IndepFun

/-!
# Finite histories of independent block draws

An iterate obtained by deterministic updates from a fixed initial state
factors through the finite tuple of preceding draws. For independent block
draws, this history is independent of the current draw, so their joint law
is the product of their marginal laws. With uniform draws on a finite
index set, the expectation of a history-dependent observable can be
computed by first averaging over the current block.

The module also supplies integrability of real observables of finite
histories and an extension of a history and current draw to a full schedule.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapters 11 and 13.
-/

@[expose] public section

noncomputable section

universe u v

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal BigOperators

section

variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, NormedSpace ℝ (Ei i)]

/-- The realized block-index history `ξ_{k-1}` encoded as the first `k` sampled indices. -/
def randomized_block_history (sampled_block : ℕ → ι) (k : ℕ) : Fin k → ι :=
  fun t ↦ sampled_block t

-- Proof sketch: unfold `randomized_block_history`; the `t`-th coordinate of the prefix history is
-- definitionally the sampled block `sampled_block t`.
/-- Evaluating the realized history `ξ_{k-1}` at the time `t < k` returns the sampled block
`i_t`. -/
@[simp] theorem randomized_block_history_apply
    (sampled_block : ℕ → ι) (k : ℕ) (t : Fin k) :
    randomized_block_history sampled_block k t = sampled_block t := rfl

/-- A process starting from a fixed state and updated deterministically from time, current state
and current draw factors at each time through the finite history of preceding draws. -/
theorem exists_history_factorization_of_update
    {S : Type*} {Ω : Type*} {x : ℕ → Ω → S} {sampled_block : ℕ → Ω → ι}
    (x0 : S) (step : ℕ → S → ι → S)
    (h_zero : x 0 = fun _ ↦ x0)
    (h_step : ∀ n ω, x (n + 1) ω = step n (x n ω) (sampled_block n ω)) :
    ∀ n, ∃ Φn : (Fin n → ι) → S,
      ∀ ω, x n ω = Φn (randomized_block_history (fun m ↦ sampled_block m ω) n) := by
  intro n
  induction n with
  | zero =>
      exact ⟨fun _ ↦ x0, congrFun h_zero⟩
  | succ n ih =>
      obtain ⟨Φn, hΦn⟩ := ih
      refine ⟨fun ξ ↦ step n (Φn (fun j ↦ ξ j.castSucc)) (ξ (Fin.last n)), ?_⟩
      intro ω
      rw [h_step, hΦn]
      rfl

section

variable {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
variable {sampled_block : ℕ → Ω → ι}

/-- Reindex a dependent tuple over `Finset.range n` as a function on `Fin n`. -/
private def historyFromRangeTuple (n : ℕ) :
    ((i : (Finset.range n : Finset ℕ)) → ι) → (Fin n → ι) :=
  fun x t ↦ x ⟨t, Finset.mem_range.mpr t.2⟩

/-- Project a dependent singleton tuple at its unique index. -/
private def currentFromSingletonTuple (n : ℕ) :
    ((i : ({n} : Finset ℕ)) → ι) → ι :=
  fun x ↦ x ⟨n, Finset.mem_singleton_self n⟩

section

omit [IsProbabilityMeasure μ] [DiscreteMeasurableSpace ι]

/-- A finite prefix of an independent sampled family is independent of the next coordinate. -/
lemma randomizedBlockHistoryIndepCurrent
    (n : ℕ)
    (h_sampled_block_meas : ∀ k, Measurable (sampled_block k))
    (h_sampled_block_indep : iIndepFun sampled_block μ) :
    IndepFun
      (fun ω ↦ randomized_block_history (fun m ↦ sampled_block m ω) n)
      (sampled_block n)
      μ := by
  classical
  -- First isolate the tuple of past coordinates and the current singleton coordinate.
  have h_range_indep :
      IndepFun
        (fun ω (i : (Finset.range n : Finset ℕ)) ↦ sampled_block i ω)
        (fun ω (i : ({n} : Finset ℕ)) ↦ sampled_block i ω) μ := by
    refine h_sampled_block_indep.indepFun_finset (Finset.range n) {n} ?_ h_sampled_block_meas
    rw [Finset.disjoint_singleton_right]
    exact Finset.notMem_range_self
  have h_historyFromRangeTuple_meas : Measurable (historyFromRangeTuple (ι := ι) n) := by
    -- Each coordinate of the reindexed tuple is just an evaluation map.
    refine Measurable.of_eval fun t ↦ ?_
    simpa [historyFromRangeTuple] using
      (measurable_pi_apply
        (a := (⟨(t : ℕ), Finset.mem_range.mpr t.2⟩ : (Finset.range n : Finset ℕ))) :
        Measurable
          (fun x : ((i : (Finset.range n : Finset ℕ)) → ι) =>
            x ⟨t, Finset.mem_range.mpr t.2⟩))
  have h_currentFromSingletonTuple_meas :
      Measurable (currentFromSingletonTuple (ι := ι) n) := by
    -- The singleton tuple projection is the evaluation at its unique index.
    simpa [currentFromSingletonTuple] using!
      (measurable_pi_apply
        (a := (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ))) :
        Measurable
          (fun x : ((i : ({n} : Finset ℕ)) → ι) =>
            x ⟨n, Finset.mem_singleton_self n⟩))
  -- Then transport those tuples to the source-facing history and current-block variables.
  simpa [historyFromRangeTuple, currentFromSingletonTuple, randomized_block_history] using!
    h_range_indep.comp h_historyFromRangeTuple_meas h_currentFromSingletonTuple_meas

end

/-- A uniform finite marginal integrates a real observable as its arithmetic average. -/
lemma sampledBlockMarginalIntegral_eq_average
    [Fintype ι]
    (n : ℕ)
    (φ : ι → ℝ)
    (h_sampled_block_meas : ∀ k, Measurable (sampled_block k))
    (h_sampled_block_uniform :
      ∀ k (i : ι), μ ((sampled_block k) ⁻¹' {i}) = 1 / (Fintype.card ι : ℝ≥0∞)) :
    MeasureTheory.integral (μ.map (sampled_block n)) φ =
      ((Fintype.card ι : ℝ)⁻¹) * (∑ i, φ i) := by
  classical
  have hφ_int : Integrable φ (μ.map (sampled_block n)) := by
    -- The marginal lives on a finite discrete space, so every real observable is integrable.
    exact Integrable.of_finite
  have h_mass :
      ∀ i : ι, (μ.map (sampled_block n)).real {i} = (Fintype.card ι : ℝ)⁻¹ := by
    intro i
    -- Rewrite the singleton mass through the map measure, then convert the ENNReal weight to `ℝ`.
    rw [MeasureTheory.measureReal_def, Measure.map_apply_of_aemeasurable
      (h_sampled_block_meas n).aemeasurable (MeasurableSet.singleton i)]
    have h_card_ne_zero_nat : Fintype.card ι ≠ 0 := by
      exact Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨i⟩)
    have h_card_ne_zero_ennreal : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast h_card_ne_zero_nat
    simpa [one_div, ENNReal.toReal_inv, h_card_ne_zero_ennreal] using
      congrArg ENNReal.toReal (h_sampled_block_uniform n i)
  -- Expand the discrete integral into singleton masses and factor out the uniform weight.
  calc
    MeasureTheory.integral (μ.map (sampled_block n)) φ
      = ∑ i, (μ.map (sampled_block n)).real {i} * φ i := by
          rw [MeasureTheory.integral_fintype hφ_int]
          simp [smul_eq_mul]
    _ = ∑ i, ((Fintype.card ι : ℝ)⁻¹) * φ i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [h_mass i]
    _ = ((Fintype.card ι : ℝ)⁻¹) * (∑ i, φ i) := by
          rw [Finset.mul_sum]

section

omit [DiscreteMeasurableSpace ι]

/-- The finite sampled-block history up to time `n - 1` is independent of the current sampled
block `i_n`, so their joint law splits as a product measure. -/
theorem randomized_block_history_current_block_jointlaw
    (n : ℕ)
    (h_sampled_block_meas : ∀ k, Measurable (sampled_block k))
    (h_sampled_block_indep : iIndepFun sampled_block μ) :
    μ.map
        (fun ω ↦
          (randomized_block_history (fun m ↦ sampled_block m ω) n, sampled_block n ω)) =
      (μ.map (fun ω ↦ randomized_block_history (fun m ↦ sampled_block m ω) n)).prod
        (μ.map (sampled_block n)) := by
  -- Convert the structural independence of `(ξ_{n-1}, i_n)` directly into the product-law identity.
  let history : Ω → Fin n → ι :=
    fun ω ↦ randomized_block_history (fun m ↦ sampled_block m ω) n
  have h_history_meas :
      Measurable history := by
    -- The history map is measurable because each coordinate is one sampled block.
    refine Measurable.of_eval fun t ↦ ?_
    simpa [history, randomized_block_history] using h_sampled_block_meas t
  simpa using
    (indepFun_iff_map_prod_eq_prod_map_map h_history_meas.aemeasurable
      (h_sampled_block_meas n).aemeasurable).1
      (randomizedBlockHistoryIndepCurrent n h_sampled_block_meas h_sampled_block_indep)

end

/-- For measurable independent uniform block samples, the expectation of a real observable
of the finite history and current block equals the expectation of its uniform average
over the current block at each history. -/
theorem randomized_block_history_current_block_average
    [Fintype ι]
    (n : ℕ)
    (ψ : (Fin n → ι) → ι → ℝ)
    (h_sampled_block_meas : ∀ k, Measurable (sampled_block k))
    (h_sampled_block_indep : iIndepFun sampled_block μ)
    (h_sampled_block_uniform :
      ∀ k (i : ι), μ ((sampled_block k) ⁻¹' {i}) = 1 / (Fintype.card ι : ℝ≥0∞)) :
    μ[fun ω ↦ ψ (randomized_block_history (fun m ↦ sampled_block m ω) n) (sampled_block n ω)] =
      μ[fun ω ↦ ((Fintype.card ι : ℝ)⁻¹) *
        (∑ i, ψ (randomized_block_history (fun m ↦ sampled_block m ω) n) i)] := by
  classical
  let history : Ω → Fin n → ι :=
    fun ω ↦ randomized_block_history (fun m ↦ sampled_block m ω) n
  let joint : Ω → (Fin n → ι) × ι :=
    fun ω ↦ (history ω, sampled_block n ω)
  have h_history_meas : Measurable history := by
    -- The history is the tuple of the first `n` sampled blocks.
    refine Measurable.of_eval fun t ↦ ?_
    simpa [history, randomized_block_history] using h_sampled_block_meas t
  have h_joint_meas : AEMeasurable joint μ := by
    -- The joint pair `(ξ_{n-1}, i_n)` is measurable componentwise.
    simpa [joint] using h_history_meas.aemeasurable.prodMk (h_sampled_block_meas n).aemeasurable
  have h_jointlaw :
      μ.map joint = (μ.map history).prod (μ.map (sampled_block n)) := by
    -- Reuse the already proved joint-law factorization after unfolding the local names.
    simpa [history, joint] using
      randomized_block_history_current_block_jointlaw
        (sampled_block := sampled_block)
        n h_sampled_block_meas h_sampled_block_indep
  have h_prod_int :
      Integrable (fun z : (Fin n → ι) × ι ↦ ψ z.1 z.2)
        ((μ.map history).prod (μ.map (sampled_block n))) := by
    -- The product law lives on a finite discrete space, so every real observable is integrable.
    exact Integrable.of_finite
  have h_avg_meas :
      AEStronglyMeasurable (fun ξ : Fin n → ι ↦ ((Fintype.card ι : ℝ)⁻¹) * (∑ i, ψ ξ i))
        (μ.map history) := by
    -- The averaging observable is measurable on the finite discrete history space.
    exact (Measurable.of_discrete :
      Measurable (fun ξ : Fin n → ι ↦ ((Fintype.card ι : ℝ)⁻¹) * (∑ i, ψ ξ i))).aestronglyMeasurable
  have h_joint_eval_meas :
      AEStronglyMeasurable (fun z : (Fin n → ι) × ι ↦ ψ z.1 z.2) (μ.map joint) := by
    exact (Measurable.of_discrete :
      Measurable (fun z : (Fin n → ι) × ι ↦ ψ z.1 z.2)).aestronglyMeasurable
  change
      MeasureTheory.integral μ
          (fun ω ↦ ψ (randomized_block_history (fun m ↦ sampled_block m ω) n) (sampled_block n ω)) =
      MeasureTheory.integral μ
          (fun ω ↦
            ((Fintype.card ι : ℝ)⁻¹) *
              (∑ i, ψ (randomized_block_history (fun m ↦ sampled_block m ω) n) i))
  calc
    MeasureTheory.integral μ
        (fun ω ↦ ψ (randomized_block_history (fun m ↦ sampled_block m ω) n) (sampled_block n ω))
      = MeasureTheory.integral (μ.map joint) (fun z : (Fin n → ι) × ι ↦ ψ z.1 z.2) := by
          -- Push the expectation through the joint random variable.
          symm
          simpa [joint, history] using integral_map h_joint_meas h_joint_eval_meas
    _ = MeasureTheory.integral
          ((μ.map history).prod (μ.map (sampled_block n)))
          (fun z : (Fin n → ι) × ι ↦ ψ z.1 z.2) := by
          rw [h_jointlaw]
    _ = MeasureTheory.integral
          (μ.map history)
          (fun ξ ↦ MeasureTheory.integral (μ.map (sampled_block n)) (ψ ξ)) := by
          rw [MeasureTheory.integral_prod _ h_prod_int]
    _ = MeasureTheory.integral
          (μ.map history)
          (fun ξ ↦ ((Fintype.card ι : ℝ)⁻¹) * (∑ i, ψ ξ i)) := by
          refine integral_congr_ae ?_
          filter_upwards with ξ
          simpa using sampledBlockMarginalIntegral_eq_average
            (sampled_block := sampled_block)
            (μ := μ) n (ψ ξ) h_sampled_block_meas h_sampled_block_uniform
    _ = MeasureTheory.integral μ
          (fun ω ↦
            ((Fintype.card ι : ℝ)⁻¹) *
              (∑ i, ψ (randomized_block_history (fun m ↦ sampled_block m ω) n) i)) := by
          -- Pull the history average back along the history random variable.
          simpa [history] using integral_map h_history_meas.aemeasurable h_avg_meas

/-- A real observable depending only on a finite block history is integrable because that history
takes values in the finite discrete type `Fin k → ι`. -/
theorem randomized_block_history_observable_integrable
    [Finite ι]
    (k : ℕ) (ψ : (Fin k → ι) → ℝ)
    (h_sampled_block_meas : ∀ n, Measurable (sampled_block n)) :
    Integrable (fun ω ↦ ψ (randomized_block_history (fun n ↦ sampled_block n ω) k)) μ := by
  classical
  let history : Ω → Fin k → ι :=
    fun ω ↦ randomized_block_history (fun n ↦ sampled_block n ω) k
  have h_history_meas : Measurable history := by
    -- The finite history is measurable coordinatewise.
    refine Measurable.of_eval fun t ↦ ?_
    simpa [history, randomized_block_history] using h_sampled_block_meas t
  have hψ_int : Integrable ψ (μ.map history) := by
    -- After mapping to the finite history space, every real observable is integrable.
    exact Integrable.of_finite
  simpa [history, randomized_block_history] using! hψ_int.comp_measurable h_history_meas

/-- A real observable of the preceding block history and the current draw is integrable when the
draws are measurable into a finite discrete space. The joint variable takes values in
`(Fin n → ι) × ι`. -/
theorem randomized_block_history_current_observable_integrable
    [Finite ι]
    (n : ℕ) (ψ : (Fin n → ι) → ι → ℝ)
    (h_sampled_block_measurable : ∀ k, Measurable (sampled_block k)) :
    Integrable
      (fun ω ↦
        ψ
          (randomized_block_history (fun m ↦ sampled_block m ω) n)
          (sampled_block n ω))
      μ := by
  let history : Ω → Fin n → ι :=
    fun ω ↦ randomized_block_history (fun m ↦ sampled_block m ω) n
  let joint : Ω → (Fin n → ι) × ι :=
    fun ω ↦ (history ω, sampled_block n ω)
  have h_history_measurable : Measurable history := by
    -- The finite sampled-block history is measurable coordinatewise.
    refine Measurable.of_eval fun t ↦ ?_
    simpa [history, randomized_block_history] using h_sampled_block_measurable t
  have h_joint_measurable : Measurable joint := by
    -- The paired history/current-block map is measurable componentwise.
    simpa [joint] using h_history_measurable.prodMk (h_sampled_block_measurable n)
  have hψ_integrable :
      Integrable (fun z : (Fin n → ι) × ι ↦ ψ z.1 z.2) (μ.map joint) := by
    -- After mapping to the finite discrete joint space, every real observable is integrable.
    exact Integrable.of_finite
  simpa [history, joint, randomized_block_history] using!
    hψ_integrable.comp_measurable h_joint_measurable

end

section

variable {ι : Type u}

/-- A finite block history `ξ : Fin n → ι` together with a current
block `i` is extended to a full schedule by reusing `i` from time `n` onward. -/
def rbpgHistoryWithCurrent
    (n : ℕ) (ξ : Fin n → ι) (i : ι) : ℕ → ι :=
  fun m ↦ if hm : m < n then ξ ⟨m, hm⟩ else i

/-- On times strictly before `n`, `rbpgHistoryWithCurrent n ξ i`
recovers the frozen history `ξ`. -/
@[simp] theorem rbpgHistoryWithCurrent_apply_lt
    (n : ℕ) (ξ : Fin n → ι) (i : ι) {m : ℕ} (hm : m < n) :
    rbpgHistoryWithCurrent n ξ i m = ξ ⟨m, hm⟩ := by
  simp [rbpgHistoryWithCurrent, hm]

/-- At time `n`, `rbpgHistoryWithCurrent n ξ i` returns the current
block `i`. -/
@[simp] theorem rbpgHistoryWithCurrent_apply_self
    (n : ℕ) (ξ : Fin n → ι) (i : ι) :
    rbpgHistoryWithCurrent n ξ i n = i := by
  simp [rbpgHistoryWithCurrent]

end
