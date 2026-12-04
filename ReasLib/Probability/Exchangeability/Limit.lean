/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.Probability.Exchangeability.ConditionalExpectation
public import ReasLib.MeasureTheory.Function.ConditionalExpectation.ReverseConvergence
public import ReasLib.MeasureTheory.Function.ConditionalExpectation
public import ReasLib.MeasureTheory.Function.LpConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Limits of exchangeable permutation averages

For an exchangeable sequence under a finite measure, the prefix permutation
averages of an integrable measurable functional converge almost surely and
in `L¹` to its conditional expectation given the exchangeable σ-algebra.
For a functional of finitely many initial coordinates, the limit also
equals the conditional expectation given the tail σ-algebra.

Specializing to the first coordinate of a real sequence gives convergence
of the Cesàro means to this common conditional expectation.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 12.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory Topology

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MeasurableSpace E]
variable {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Under a finite measure, the factorial-normalized prefix permutation averages of a measurable
real sequence functional with integrable sample evaluation converge almost surely and in `L¹`
to its conditional expectation given the exchangeable sigma-algebra. -/
theorem IsExchangeable.exchangeableAverage_tendsto_condExp {X : ℕ → Ω → E}
    (hX : IsExchangeable X μ) (hX_meas : ∀ n, Measurable (X n))
    {ψ : (ℕ → E) → ℝ} (hψ_meas : Measurable ψ)
    (hψ_int : Integrable (ψ ∘ Function.swap X) μ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ exchangeableAverage n ψ (Function.swap X ω)) atTop
      (nhds (μ[ψ ∘ Function.swap X | exchangeableSigmaAlgebra (Function.swap X)] ω))) ∧
    TendstoInLp 1 μ (fun n ↦ exchangeableAverage n ψ ∘ Function.swap X)
      (μ[ψ ∘ Function.swap X | exchangeableSigmaAlgebra (Function.swap X)]) := by
  let Xseq := Function.swap X
  have hXseq_meas : Measurable Xseq := by
    -- measurability of the process map is coordinatewise measurability.
    rw [measurable_pi_iff]
    intro i
    simpa [Function.swap] using hX_meas i
  let Y := ψ ∘ Xseq
  let m : ℕ → MeasurableSpace Ω := fun n ↦ nExchangeableSigmaAlgebra Xseq n
  have hm_le : ∀ n, m n ≤ (inferInstance : MeasurableSpace Ω) := by
    intro n
    exact nExchangeableSigmaAlgebra_le hXseq_meas n
  have hm_anti : Antitone m := nExchangeableSigmaAlgebra_antitone (X := Xseq)
  have hstage :
      ∀ᵐ ω ∂μ, ∀ n, μ[Y | m n] ω = exchangeableAverage n ψ (Xseq ω) := by
    rw [ae_all_iff]
    intro n
    change μ[ψ ∘ Function.swap X | nExchangeableSigmaAlgebra (Function.swap X) n] =ᵐ[μ]
      exchangeableAverage n ψ ∘ Function.swap X
    exact hX.condExp_eq_prefix_permutation_average hX_meas hψ_meas hψ_int n
  have hae :
      ∀ᵐ ω ∂μ,
        Tendsto (fun n ↦ exchangeableAverage n ψ (Xseq ω)) atTop
          (nhds (μ[Y | ⨅ n, m n] ω)) := by
    have hcond :
        ∀ᵐ ω ∂μ, Tendsto (fun n ↦ μ[Y | m n] ω) atTop (nhds (μ[Y | ⨅ n, m n] ω)) :=
      tendsto_ae_condExp_iInf_of_antitone (μ := μ) (m := m) hm_le hm_anti hψ_int
    filter_upwards [hstage, hcond] with ω hstageω hcondω
    have hfun :
        (fun n ↦ exchangeableAverage n ψ (Xseq ω)) = fun n ↦ μ[Y | m n] ω := by
      funext n
      exact (hstageω n).symm
    simpa [hfun] using hcondω
  have hmem_stage : ∀ n, MemLp (μ[Y | m n]) 1 μ := by
    intro n
    exact memLp_one_iff_integrable.mpr (MeasureTheory.integrable_condExp (f := Y))
  have hmem_limit : MemLp (μ[Y | ⨅ n, m n]) 1 μ := by
    exact memLp_one_iff_integrable.mpr (MeasureTheory.integrable_condExp (f := Y))
  have hnorm_cond :
      Tendsto (fun n ↦ eLpNorm (μ[Y | m n] - μ[Y | ⨅ n, m n]) 1 μ) atTop (nhds 0) :=
    tendsto_eLpNorm_condExp_iInf_of_antitone (μ := μ) (m := m) hm_le hm_anti hψ_int
  have hnorm :
      Tendsto
        (fun n ↦ eLpNorm (exchangeableAverage n ψ ∘ Xseq - μ[Y | ⨅ n, m n]) 1 μ)
        atTop (nhds 0) := by
    have hEq :
        (fun n ↦ eLpNorm (exchangeableAverage n ψ ∘ Xseq - μ[Y | ⨅ n, m n]) 1 μ) =
          fun n ↦ eLpNorm (μ[Y | m n] - μ[Y | ⨅ n, m n]) 1 μ := by
      funext n
      refine eLpNorm_congr_ae ?_
      exact
        ((hX.condExp_eq_prefix_permutation_average hX_meas hψ_meas hψ_int n).symm).sub
          Filter.EventuallyEq.rfl
    simpa [hEq] using hnorm_cond
  have hmem_avg : ∀ n, MemLp (exchangeableAverage n ψ ∘ Xseq) 1 μ := by
    intro n
    exact
      (memLp_congr_ae
        (hX.condExp_eq_prefix_permutation_average hX_meas hψ_meas hψ_int n)).1
        (hmem_stage n)
  rw [exchangeableSigmaAlgebra_eq_iInf_nExchangeableSigmaAlgebra (X := X)]
  exact ⟨hae, (tendstoInLp_iff_tendsto_eLpNorm).2 ⟨hmem_avg, hmem_limit, hnorm⟩⟩

variable {k : ℕ} {X : ℕ → Ω → E} {φ : (Fin k → E) → ℝ}

/-- The `l`th tail stage of `X` is the sigma-algebra generated by the
coordinates from `l` onward. -/
private abbrev tailStage (l : ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ Set.Ici l, MeasurableSpace.comap (X i) inferInstance

/-- A measurable test on the first `k` coordinates lifts to a measurable sequence functional. -/
private theorem measurable_psi (hφ_meas : Measurable φ) :
    Measurable (fun x : ℕ → E ↦ φ (fun i : Fin k ↦ x i)) := by
  -- the coordinate projection `x ↦ fun i ↦ x i` is measurable into `E^k`, so
  -- composing it with `φ` yields the required measurability.
  refine hφ_meas.comp ?_
  refine measurable_pi_lambda _ fun i ↦ ?_
  simpa using (measurable_pi_apply (i : ℕ) : Measurable fun x : ℕ → E ↦ x i)

omit [MeasurableSpace Ω] in
/-- The tail stages form a decreasing family. -/
private theorem tailStage_antitone :
    Antitone (tailStage (X := X)) := by
  intro l m hlm
  -- later tail stages generate fewer coordinates, so they define smaller
  -- sigma-algebras.
  refine iSup_le fun i ↦ iSup_le fun hi ↦ ?_
  exact le_iSup_of_le i <| le_iSup_of_le (show i ∈ Set.Ici l from le_trans hlm hi) le_rfl

/-- Conditioning the exchangeable conditional expectation on the tail
sigma-algebra is the same as conditioning the original sample test on the tail sigma-algebra. -/
private theorem condExp_exchangeableCondExp_tail_ae_eq_condExp_tail
    (hX_meas : ∀ n, Measurable (X n)) :
    μ[μ[(fun ω ↦ φ (fun i : Fin k ↦ X i ω)) | exchangeableSigmaAlgebra (Function.swap X)] |
      tailRandomVariableMeasurableSpace X] =ᵐ[μ]
      μ[(fun ω ↦ φ (fun i : Fin k ↦ X i ω)) | tailRandomVariableMeasurableSpace X] := by
  let Xseq := Function.swap X
  have hXseq_meas : Measurable Xseq := by
    -- as above, the sample-sequence map is measurable coordinatewise.
    rw [measurable_pi_iff]
    intro i
    simpa [Function.swap] using hX_meas i
  -- the tail sigma-algebra sits below the exchangeable sigma-algebra, so a second
  -- conditioning step collapses by the tower property.
  exact condExp_condExp_of_le
    (MeasurableSpace.tail_le_exchangeable_of_sequence X)
    (exchangeableSigmaAlgebra_le hXseq_meas)

/-- Truncate the permutation average by keeping only permutations whose
first `k` images lie in the tail block `Ici l`. -/
private noncomputable def tailApprox (l n : ℕ) : (ℕ → E) → ℝ :=
  fun x ↦
    if hkn : k ≤ n then
      (∑ ρ : Equiv.Perm (Fin n),
        if ∀ i : Fin k, l ≤ (ρ (Fin.castLE hkn i) : ℕ) then
          φ (fun i : Fin k ↦ permutePrefix n ρ x i)
        else 0) / Nat.factorial n
    else 0

omit [MeasurableSpace Ω] in
/-- A good permutation summand in `tailApprox` only depends on tail coordinates. -/
private theorem measurable_tailApproxSummand
    (hφ_meas : Measurable φ) {l n : ℕ} (hkn : k ≤ n) (ρ : Equiv.Perm (Fin n))
    (hgood : ∀ i : Fin k, l ≤ (ρ (Fin.castLE hkn i) : ℕ)) :
    Measurable[tailStage (X := X) l]
      (fun ω ↦ φ (fun i : Fin k ↦ permutePrefix n ρ (Function.swap X ω) i)) := by
  let Xseq := Function.swap X
  let ψ : (ℕ → E) → ℝ := fun x ↦ φ (fun i : Fin k ↦ x i)
  have hcoord :
      ∀ i : Fin k, Measurable[tailStage (X := X) l] (fun ω ↦ X (ρ (Fin.castLE hkn i)) ω) := by
    intro i
    -- every coordinate read by the good permutation lies in the tail stage by
    -- assumption, so its coordinate map is measurable for that stage.
    refine Measurable.of_comap_le ?_
    change MeasurableSpace.comap (X (ρ (Fin.castLE hkn i))) inferInstance ≤
      ⨆ j ∈ Set.Ici l, MeasurableSpace.comap (X j) inferInstance
    exact le_iSup_of_le (ρ (Fin.castLE hkn i) : ℕ) (le_iSup_of_le (hgood i) le_rfl)
  have htuple :
      Measurable[tailStage (X := X) l]
        (fun ω ↦ fun i : Fin k ↦ X (ρ (Fin.castLE hkn i)) ω) := by
    exact @measurable_pi_lambda _ _ _ (tailStage (X := X) l) _ _ hcoord
  have hcore :
      Measurable[tailStage (X := X) l]
        (fun ω ↦ φ (fun i : Fin k ↦ X (ρ (Fin.castLE hkn i)) ω)) :=
    hφ_meas.comp htuple
  -- rewrite the summand into the explicit `k`-tuple of tail coordinates.
  have hEq :
      (fun ω ↦ ψ (permutePrefix n ρ (Xseq ω))) =
        fun ω ↦ φ (fun i : Fin k ↦ X (ρ (Fin.castLE hkn i)) ω) := by
    funext ω
    change φ (fun i : Fin k ↦ permutePrefix n ρ (Xseq ω) i) =
      φ (fun i : Fin k ↦ X (ρ (Fin.castLE hkn i)) ω)
    refine congrArg φ ?_
    funext i
    simpa using
      (permutePrefix_eval_fin ρ (Xseq ω) (Fin.castLE hkn i))
  change Measurable[tailStage (X := X) l] (fun ω ↦ ψ (permutePrefix n ρ (Xseq ω)))
  rwa [hEq]

/-- The tail truncation is measurable for the fixed tail stage. -/
private theorem tailApprox_measurable
    (hφ_meas : Measurable φ) (l n : ℕ) :
    Measurable[tailStage (X := X) l] (tailApprox (k := k) (φ := φ) l n ∘ Function.swap X) := by
  let Xseq := Function.swap X
  let ψ : (ℕ → E) → ℝ := fun x ↦ φ (fun i : Fin k ↦ x i)
  classical
  by_cases hkn : k ≤ n
  · have hsum :
        Measurable[tailStage (X := X) l]
          (fun ω ↦
            ∑ ρ : Equiv.Perm (Fin n),
              if hgood : ∀ i : Fin k, l ≤ (ρ (Fin.castLE hkn i) : ℕ) then
                ψ (permutePrefix n ρ (Xseq ω))
              else 0) := by
      refine Finset.measurable_fun_sum (Finset.univ : Finset (Equiv.Perm (Fin n))) ?_
      intro ρ hρ
      by_cases hgood : ∀ i : Fin k, l ≤ (ρ (Fin.castLE hkn i) : ℕ)
      · simpa [hgood] using
          measurable_tailApproxSummand (X := X) (φ := φ) hφ_meas hkn ρ hgood
      · simp [hgood]
    -- divide the measurable finite sum by the constant normalizing factor.
    have hEq :
        tailApprox (k := k) (φ := φ) l n ∘ Xseq =
          fun ω ↦
            (∑ ρ : Equiv.Perm (Fin n),
              if hgood : ∀ i : Fin k, l ≤ (ρ (Fin.castLE hkn i) : ℕ) then
                ψ (permutePrefix n ρ (Xseq ω))
              else 0) / Nat.factorial n := by
      funext ω
      simp [tailApprox, hkn, ψ]
    change Measurable[tailStage (X := X) l] (tailApprox (φ := φ) l n ∘ Xseq)
    rw [hEq]
    exact hsum.div_const (Nat.factorial n : ℝ)
  · have hzero : tailApprox (k := k) (φ := φ) l n ∘ Xseq = fun _ : Ω ↦ (0 : ℝ) := by
        funext ω
        simp [tailApprox, hkn]
    change Measurable[tailStage (X := X) l] (tailApprox (φ := φ) l n ∘ Xseq)
    rw [hzero]
    exact measurable_const

/-- The permutations hitting the first `l` coordinates among the first
`k` slots are at most `k * l * (n - 1)!` in number. -/
private theorem card_badPermutations_le (l n : ℕ) (hkn : k ≤ n) (hln : l ≤ n) :
    Fintype.card
        {ρ : Equiv.Perm (Fin n) //
          ∃ i : Fin k, ∃ j : Fin l,
            ρ (Fin.castLE hkn i) = Fin.castLEEmb hln j} ≤
      k * l * Nat.factorial (n - 1) := by
  classical
  let badEmbedding :
      {ρ : Equiv.Perm (Fin n) //
        ∃ i : Fin k, ∃ j : Fin l,
          ρ (Fin.castLE hkn i) = Fin.castLEEmb hln j} ↪
        Sigma fun i : Fin k ↦
          Sigma fun j : Fin l ↦
            {ρ : Equiv.Perm (Fin n) //
              ρ (Fin.castLE hkn i) = Fin.castLEEmb hln j} :=
    { toFun := fun ρ ↦
        let hi : ∃ i : Fin k, ∃ j : Fin l,
            ρ.1 (Fin.castLE hkn i) = Fin.castLEEmb hln j := ρ.2
        let i : Fin k := Classical.choose hi
        let hj : ∃ j : Fin l, ρ.1 (Fin.castLE hkn i) = Fin.castLEEmb hln j :=
          Classical.choose_spec hi
        let j : Fin l := Classical.choose hj
        ⟨i, j, ⟨ρ.1, Classical.choose_spec hj⟩⟩
      inj' := by
        intro ρ τ h
        exact Subtype.ext <| by
          simpa using congrArg (fun z ↦ z.2.2.1) h }
  calc
    Fintype.card
        {ρ : Equiv.Perm (Fin n) //
          ∃ i : Fin k, ∃ j : Fin l,
            ρ (Fin.castLE hkn i) = Fin.castLEEmb hln j} ≤
        Fintype.card
          (Sigma fun i : Fin k ↦
            Sigma fun j : Fin l ↦
              {ρ : Equiv.Perm (Fin n) //
                ρ (Fin.castLE hkn i) = Fin.castLEEmb hln j}) :=
      Fintype.card_le_of_embedding badEmbedding
    _ = ∑ i : Fin k, ∑ j : Fin l,
          Fintype.card
            {ρ : Equiv.Perm (Fin n) //
              ρ (Fin.castLE hkn i) = Fin.castLEEmb hln j} := by
          rw [Fintype.card_sigma]
          refine Finset.sum_congr rfl ?_
          intro i hi
          exact Fintype.card_sigma
    _ = ∑ i : Fin k, ∑ _j : Fin l, Nat.factorial (n - 1) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          refine Finset.sum_congr rfl ?_
          intro j hj
          simpa using
            (Equiv.Perm.card_apply_fiber_fin (Fin.castLE hkn i) (Fin.castLEEmb hln j))
    _ = k * l * Nat.factorial (n - 1) := by
          simp [mul_assoc]

/-- Each tail truncation belongs to `L¹`. -/
private theorem tailApprox_memLp_one
    (hX : IsExchangeable X μ)
    (hφ_meas : Measurable φ) (hφ_int : Integrable (fun ω ↦ φ (fun i : Fin k ↦ X i ω)) μ)
    (l n : ℕ) :
    MemLp (tailApprox (k := k) (φ := φ) l n ∘ Function.swap X) 1 μ := by
  let Xseq := Function.swap X
  let ψ : (ℕ → E) → ℝ := fun x ↦ φ (fun i : Fin k ↦ x i)
  classical
  by_cases hkn : k ≤ n
  · let g : Equiv.Perm (Fin n) → Ω → ℝ := fun ρ ω ↦
      if hgood : ∀ i : Fin k, l ≤ (ρ (Fin.castLE hkn i) : ℕ) then
        ψ (permutePrefix n ρ (Xseq ω))
      else 0
    have hg_int : ∀ ρ : Equiv.Perm (Fin n), Integrable (g ρ) μ := by
      intro ρ
      by_cases hgood : ∀ i : Fin k, l ≤ (ρ (Fin.castLE hkn i) : ℕ)
      · -- a good permutation summand is a permuted copy of `Y`, so it is
        -- integrable by exchangeability.
        have hg : Integrable (fun ω ↦ ψ (permutePrefix n ρ (Xseq ω))) μ :=
          ((hX.identDistrib_permutePrefix n ρ).comp (measurable_psi hφ_meas)).integrable_snd hφ_int
        simpa [g, hgood] using hg
      · simp [g, hgood]
    have hsum_int :
        Integrable (fun ω ↦ ∑ ρ : Equiv.Perm (Fin n), g ρ ω) μ := by
      simpa [g] using
        (MeasureTheory.integrable_finsetSum (μ := μ)
          (Finset.univ : Finset (Equiv.Perm (Fin n))) fun ρ hρ ↦ hg_int ρ)
    have hEq :
        tailApprox (k := k) (φ := φ) l n ∘ Xseq =
          fun ω ↦ (∑ ρ : Equiv.Perm (Fin n), g ρ ω) / Nat.factorial n := by
      funext ω
      simp [tailApprox, g, hkn, ψ]
    -- divide the integrable finite sum by the constant normalization factor.
    change MemLp (tailApprox (φ := φ) l n ∘ Xseq) 1 μ
    rw [hEq, memLp_one_iff_integrable]
    exact hsum_int.div_const (Nat.factorial n : ℝ)
  · have hzero : tailApprox (k := k) (φ := φ) l n ∘ Xseq = fun _ : Ω ↦ (0 : ℝ) := by
      funext ω
      simp [tailApprox, hkn]
    change MemLp (tailApprox (φ := φ) l n ∘ Xseq) 1 μ
    rw [hzero, memLp_one_iff_integrable]
    exact integrable_zero Ω ℝ μ

/-- The tail truncations approximate the exchangeable averages in
`L¹` for each fixed tail stage. -/
private theorem tendsto_eLpNorm_tailApprox_sub_exchangeableAverage
    (hX : IsExchangeable X μ) (hX_meas : ∀ n, Measurable (X n))
    (hφ_meas : Measurable φ) (hφ_int : Integrable (fun ω ↦ φ (fun i : Fin k ↦ X i ω)) μ)
    (l : ℕ) :
    Tendsto
      (fun n ↦
        eLpNorm
          (tailApprox (k := k) (φ := φ) l n ∘ Function.swap X -
            exchangeableAverage n (fun x ↦ φ (fun i : Fin k ↦ x i)) ∘ Function.swap X) 1 μ)
      atTop
      (nhds 0) := by
  let Xseq := Function.swap X
  let ψ : (ℕ → E) → ℝ := fun x ↦ φ (fun i : Fin k ↦ x i)
  let Y := ψ ∘ Xseq
  have hXseq_meas : Measurable Xseq := by
    -- measurability of the sequence-valued sample map is coordinatewise.
    rw [measurable_pi_iff]
    intro i
    simpa [Function.swap] using hX_meas i
  have hs_meas :
      ∀ n : ℕ, ∀ ρ : Equiv.Perm (Fin n),
        Measurable (fun ω ↦ ψ (permutePrefix n ρ (Xseq ω))) := by
    intro n ρ
    exact (measurable_psi (φ := φ) hφ_meas).comp
      ((measurable_permutePrefix (E := E) n ρ).comp hXseq_meas)
  have hY_norm : eLpNorm Y 1 μ = ENNReal.ofReal (lpNorm Y 1 μ) :=
    (ofReal_lpNorm (memLp_one_iff_integrable.mpr hφ_int)).symm
  have hbound :
      ∀ᶠ n in atTop,
        eLpNorm
            (tailApprox (k := k) (φ := φ) l n ∘ Xseq - exchangeableAverage n ψ ∘ Xseq) 1 μ ≤
          ENNReal.ofReal (((k * l : ℝ) * lpNorm Y 1 μ) / n) := by
    refine Filter.eventually_atTop.2 ?_
    refine ⟨max (max k l) 1, ?_⟩
    intro n hn
    have hmax : max k l ≤ n := le_trans (le_max_left _ _) hn
    have hkn : k ≤ n := le_trans (le_max_left _ _) hmax
    have hln : l ≤ n := le_trans (le_max_right _ _) hmax
    have hn_pos : 0 < n := lt_of_lt_of_le (by simp) (le_trans (le_max_right _ _) hn)
    have hn_cast_ne : (n : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hn_pos)
    let bad : Equiv.Perm (Fin n) → Prop := fun ρ ↦
      ∃ i : Fin k, ∃ j : Fin l, ρ (Fin.castLE hkn i) = Fin.castLEEmb hln j
    let g : Equiv.Perm (Fin n) → Ω → ℝ := fun ρ ω ↦
      if bad ρ then -ψ (permutePrefix n ρ (Xseq ω)) else 0
    have hbad_iff :
        ∀ ρ : Equiv.Perm (Fin n),
          (¬ ∀ i : Fin k, l ≤ (ρ (Fin.castLE hkn i) : ℕ)) ↔ bad ρ := by
      intro ρ
      constructor
      · intro hρ
        push Not at hρ
        rcases hρ with ⟨i, hi⟩
        refine ⟨i, ⟨⟨ρ (Fin.castLE hkn i), hi⟩, ?_⟩⟩
        ext
        rfl
      · rintro ⟨i, j, hρ⟩ hgood
        have : l ≤ ((Fin.castLEEmb hln j : Fin n) : ℕ) := by
          simpa [hρ] using hgood i
        exact (not_le_of_gt j.2) this
    have hg_aesm : ∀ ρ : Equiv.Perm (Fin n), AEStronglyMeasurable (g ρ) μ := by
      intro ρ
      by_cases hbad : bad ρ
      · have hneg : AEStronglyMeasurable (fun ω ↦ -ψ (permutePrefix n ρ (Xseq ω))) μ :=
          (hs_meas n ρ).aestronglyMeasurable.neg
        simpa only [g, if_pos hbad] using hneg
      · simpa [g, hbad] using
          (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Ω ↦ (0 : ℝ)) μ)
    have hterm :
        ∀ ρ : Equiv.Perm (Fin n), ∀ ω : Ω,
          (if hgood : ∀ i : Fin k, l ≤ (ρ (Fin.castLE hkn i) : ℕ) then
              ψ (permutePrefix n ρ (Xseq ω))
            else 0) - ψ (permutePrefix n ρ (Xseq ω)) =
            g ρ ω := by
      intro ρ ω
      by_cases hgood : ∀ i : Fin k, l ≤ (ρ (Fin.castLE hkn i) : ℕ)
      · have hnot_bad : ¬ bad ρ := by
          intro hbad
          exact (hbad_iff ρ).2 hbad hgood
        simp [g, hgood, hnot_bad]
      · have hbad : bad ρ := (hbad_iff ρ).1 hgood
        simp [g, hgood, hbad]
    have hEq :
        tailApprox (k := k) (φ := φ) l n ∘ Xseq - exchangeableAverage n ψ ∘ Xseq =
          (1 / Nat.factorial n : ℝ) • fun ω ↦ ∑ ρ : Equiv.Perm (Fin n), g ρ ω := by
      funext ω
      -- after subtracting the full average, only the bad permutations survive.
      calc
        tailApprox (k := k) (φ := φ) l n (Xseq ω) - exchangeableAverage n ψ (Xseq ω) =
            (((∑ ρ : Equiv.Perm (Fin n),
                if hgood : ∀ i : Fin k, l ≤ (ρ (Fin.castLE hkn i) : ℕ) then
                  ψ (permutePrefix n ρ (Xseq ω))
                else 0) -
              ∑ ρ : Equiv.Perm (Fin n), ψ (permutePrefix n ρ (Xseq ω))) /
              Nat.factorial n) := by
              simp [tailApprox, exchangeableAverage, hkn, sub_div, ψ]
        _ =
            ((∑ ρ : Equiv.Perm (Fin n),
                ((if hgood : ∀ i : Fin k, l ≤ (ρ (Fin.castLE hkn i) : ℕ) then
                    ψ (permutePrefix n ρ (Xseq ω))
                  else 0) -
                  ψ (permutePrefix n ρ (Xseq ω)))) /
              Nat.factorial n) := by
              congr 1
              rw [← Finset.sum_sub_distrib]
        _ = ((∑ ρ : Equiv.Perm (Fin n), g ρ ω) / Nat.factorial n) := by
              congr 1
              exact Finset.sum_congr rfl fun ρ hρ ↦ hterm ρ ω
        _ = (1 / Nat.factorial n : ℝ) * (∑ ρ : Equiv.Perm (Fin n), g ρ ω) := by
              ring
        _ = ((1 / Nat.factorial n : ℝ) • fun ω ↦ ∑ ρ : Equiv.Perm (Fin n), g ρ ω) ω := by
              rfl
    have hperm_eLpNorm :
        ∀ ρ : Equiv.Perm (Fin n),
          eLpNorm (fun ω ↦ ψ (permutePrefix n ρ (Xseq ω))) 1 μ =
            ENNReal.ofReal (lpNorm Y 1 μ) := by
      intro ρ
      exact (((hX.identDistrib_permutePrefix n ρ).comp
        (measurable_psi hφ_meas)).eLpNorm_eq 1).symm.trans hY_norm
    have hterm_norm :
        ∀ ρ : Equiv.Perm (Fin n),
          eLpNorm (g ρ) 1 μ = if bad ρ then ENNReal.ofReal (lpNorm Y 1 μ) else 0 := by
      intro ρ
      by_cases hbad : bad ρ
      · have hneg :
            eLpNorm (fun ω ↦ -ψ (permutePrefix n ρ (Xseq ω))) 1 μ =
              ENNReal.ofReal (lpNorm Y 1 μ) := by
          calc
            eLpNorm (fun ω ↦ -ψ (permutePrefix n ρ (Xseq ω))) 1 μ =
                eLpNorm (-(fun ω ↦ ψ (permutePrefix n ρ (Xseq ω)))) 1 μ := by
                  rfl
            _ = eLpNorm (fun ω ↦ ψ (permutePrefix n ρ (Xseq ω))) 1 μ := by
                  let s : Ω → ℝ := fun ω ↦ ψ (permutePrefix n ρ (Xseq ω))
                  have hneg' : eLpNorm (-s) 1 μ = eLpNorm s 1 μ := by
                    rw [MeasureTheory.eLpNorm_neg]
                  exact hneg'
            _ = ENNReal.ofReal (lpNorm Y 1 μ) := hperm_eLpNorm ρ
        simpa [g, hbad] using hneg
      · simp [g, hbad]
    have hsum_norm :
        ∑ ρ : Equiv.Perm (Fin n), eLpNorm (g ρ) 1 μ =
          ((Finset.univ.filter bad).card : ENNReal) * ENNReal.ofReal (lpNorm Y 1 μ) := by
      calc
        ∑ ρ : Equiv.Perm (Fin n), eLpNorm (g ρ) 1 μ =
            ∑ ρ : Equiv.Perm (Fin n),
              if bad ρ then ENNReal.ofReal (lpNorm Y 1 μ) else 0 := by
                refine Finset.sum_congr rfl ?_
                intro ρ hρ
                exact hterm_norm ρ
        _ = ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter bad).sum
              (fun _ ↦ ENNReal.ofReal (lpNorm Y 1 μ)) := by
                simpa using
                  (Finset.sum_filter
                    (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
                    (p := bad)
                    (f := fun _ ↦ ENNReal.ofReal (lpNorm Y 1 μ))).symm
        _ = ((Finset.univ.filter bad).card : ENNReal) * ENNReal.ofReal (lpNorm Y 1 μ) := by
              simp
    have hcard_le :
        (Finset.univ.filter bad).card ≤ k * l * Nat.factorial (n - 1) := by
      simpa [Fintype.card_subtype, bad] using
        card_badPermutations_le (k := k) (l := l) (n := n) hkn hln
    have hsum_norm_le :
        ∑ ρ : Equiv.Perm (Fin n), eLpNorm (g ρ) 1 μ ≤
          ENNReal.ofReal (lpNorm Y 1 μ) * (k * l * Nat.factorial (n - 1) : ENNReal) := by
      rw [hsum_norm, mul_comm]
      simpa [mul_comm] using
        mul_le_mul_left
          (show ((Finset.univ.filter bad).card : ENNReal) ≤
              (k * l * Nat.factorial (n - 1) : ENNReal) by
            exact_mod_cast hcard_le)
          (ENNReal.ofReal (lpNorm Y 1 μ))
    have htriangle :
        eLpNorm (fun ω ↦ ∑ ρ : Equiv.Perm (Fin n), g ρ ω) 1 μ ≤
          ∑ ρ : Equiv.Perm (Fin n), eLpNorm (g ρ) 1 μ := by
      have hsum_le :
          eLpNorm ((Finset.univ : Finset (Equiv.Perm (Fin n))).sum g) 1 μ ≤
            (Finset.univ : Finset (Equiv.Perm (Fin n))).sum (fun ρ ↦ eLpNorm (g ρ) 1 μ) := by
        refine MeasureTheory.eLpNorm_sum_le ?_ ?_
        · intro ρ hρ
          exact hg_aesm ρ
        · norm_num
      have hsum_eq :
          ((Finset.univ : Finset (Equiv.Perm (Fin n))).sum g) =
            fun ω ↦ ∑ ρ : Equiv.Perm (Fin n), g ρ ω := by
        funext ω
        simp [Finset.sum_apply]
      simpa [hsum_eq] using hsum_le
    have hscalar_arith :
        ‖(1 / Nat.factorial n : ℝ)‖ₑ *
            (ENNReal.ofReal (lpNorm Y 1 μ) *
              (k * l * Nat.factorial (n - 1) : ENNReal)) =
          ENNReal.ofReal (((k * l : ℝ) * lpNorm Y 1 μ) / n) := by
      have hfact :
          (Nat.factorial n : ℝ) = n * Nat.factorial (n - 1) := by
        exact_mod_cast (Nat.mul_factorial_pred (Nat.ne_of_gt hn_pos)).symm
      have hlp_nonneg : 0 ≤ lpNorm Y 1 μ := by
        exact MeasureTheory.lpNorm_nonneg
      have hnat :
          (k * l * Nat.factorial (n - 1) : ENNReal) =
            ENNReal.ofReal (k * l * Nat.factorial (n - 1) : ℝ) := by
        simpa using (ENNReal.ofReal_natCast (k * l * Nat.factorial (n - 1))).symm
      rw [one_div, enorm_inv (by positivity), Real.enorm_natCast, ← ENNReal.div_eq_inv_mul]
      rw [hnat, ← ENNReal.ofReal_mul hlp_nonneg, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_div_of_pos (show (0 : ℝ) < Nat.factorial n by positivity)]
      congr 1
      rw [hfact]
      field_simp [hn_cast_ne]
    calc
      eLpNorm
          (tailApprox (k := k) (φ := φ) l n ∘ Xseq - exchangeableAverage n ψ ∘ Xseq) 1 μ =
          ‖(1 / Nat.factorial n : ℝ)‖ₑ *
            eLpNorm (fun ω ↦ ∑ ρ : Equiv.Perm (Fin n), g ρ ω) 1 μ := by
              rw [hEq, MeasureTheory.eLpNorm_const_smul]
      _ ≤ ‖(1 / Nat.factorial n : ℝ)‖ₑ *
            (∑ ρ : Equiv.Perm (Fin n), eLpNorm (g ρ) 1 μ) := by
              simpa [mul_comm] using mul_le_mul_left htriangle ‖(1 / Nat.factorial n : ℝ)‖ₑ
      _ ≤ ‖(1 / Nat.factorial n : ℝ)‖ₑ *
            (ENNReal.ofReal (lpNorm Y 1 μ) *
              (k * l * Nat.factorial (n - 1) : ENNReal)) := by
              simpa [mul_assoc, mul_left_comm, mul_comm] using
                mul_le_mul_left hsum_norm_le ‖(1 / Nat.factorial n : ℝ)‖ₑ
      _ = ENNReal.ofReal (((k * l : ℝ) * lpNorm Y 1 μ) / n) := hscalar_arith
  have hmajorant :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((k * l : ℝ) * lpNorm Y 1 μ) / n)) atTop (nhds 0) := by
    simpa using
      (ENNReal.tendsto_ofReal
        (tendsto_const_div_atTop_nhds_zero_nat ((k * l : ℝ) * lpNorm Y 1 μ)))
  -- squeeze the truncation error between `0` and the explicit `O(1 / n)` bound.
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmajorant
    (Filter.Eventually.of_forall fun _ ↦ zero_le)
    hbound

/-- Conditioning the exchangeable expectation of a finite-coordinate test on any fixed tail
stage leaves it unchanged almost everywhere. -/
private theorem condExp_exchangeableCondExp_tailStage_ae_eq_self
    (hX : IsExchangeable X μ) (hX_meas : ∀ n, Measurable (X n))
    (hφ_meas : Measurable φ) (hφ_int : Integrable (fun ω ↦ φ (fun i : Fin k ↦ X i ω)) μ)
    (l : ℕ) :
    μ[μ[(fun ω ↦ φ (fun i : Fin k ↦ X i ω)) | exchangeableSigmaAlgebra (Function.swap X)] |
      tailStage (X := X) l] =ᵐ[μ]
      μ[(fun ω ↦ φ (fun i : Fin k ↦ X i ω)) | exchangeableSigmaAlgebra (Function.swap X)] := by
  let Xseq := Function.swap X
  let ψ : (ℕ → E) → ℝ := fun x ↦ φ (fun i : Fin k ↦ x i)
  let Y := ψ ∘ Xseq
  let G := μ[Y | exchangeableSigmaAlgebra Xseq]
  let A : ℕ → Ω → ℝ := fun n ↦ exchangeableAverage n ψ ∘ Xseq
  let T : ℕ → Ω → ℝ := fun n ↦ tailApprox (k := k) (φ := φ) l n ∘ Xseq
  have hF_le : tailStage (X := X) l ≤ (inferInstance : MeasurableSpace Ω) := by
    -- each generator of the fixed tail stage comes from a measurable coordinate.
    refine iSup_le fun i ↦ iSup_le fun hi ↦ ?_
    exact (hX_meas i).comap_le
  have hA_mem : ∀ n, MemLp (A n) 1 μ := by
    intro n
    exact
      (memLp_congr_ae
        (hX.condExp_eq_prefix_permutation_average hX_meas (measurable_psi hφ_meas) hφ_int n)).1
        (memLp_one_iff_integrable.mpr (MeasureTheory.integrable_condExp (f := Y)))
  have hT_mem : ∀ n, MemLp (T n) 1 μ := by
    intro n
    simpa [T] using
      tailApprox_memLp_one (X := X) (μ := μ) (φ := φ) hX hφ_meas hφ_int l n
  have hT_cond : ∀ n, μ[T n | tailStage (X := X) l] =ᵐ[μ] T n := by
    intro n
    have hT_int : Integrable (T n) μ := memLp_one_iff_integrable.mp (hT_mem n)
    -- the truncation uses only tail coordinates, so conditioning on that stage
    -- does nothing.
    simpa [T] using
      (Filter.EventuallyEq.of_eq <|
        condExp_of_stronglyMeasurable hF_le
          ((tailApprox_measurable (X := X) (φ := φ) hφ_meas l n).stronglyMeasurable)
          hT_int)
  have hApprox :
      Tendsto (fun n ↦ eLpNorm (T n - A n) 1 μ) atTop (nhds 0) := by
    simpa [T, A] using
      tendsto_eLpNorm_tailApprox_sub_exchangeableAverage
        (X := X) (μ := μ) (φ := φ) hX hX_meas hφ_meas hφ_int l
  have hResidual_bound :
      ∀ n,
        eLpNorm (A n - μ[A n | tailStage (X := X) l]) 1 μ ≤
          eLpNorm (A n - T n) 1 μ + eLpNorm (A n - T n) 1 μ := by
    intro n
    have hA_int : Integrable (A n) μ := memLp_one_iff_integrable.mp (hA_mem n)
    have hT_int : Integrable (T n) μ := memLp_one_iff_integrable.mp (hT_mem n)
    have hDiff :
        A n - μ[A n | tailStage (X := X) l] =ᵐ[μ]
          (A n - T n) - μ[A n - T n | tailStage (X := X) l] := by
      have hcond_sub :
          μ[A n - T n | tailStage (X := X) l] =ᵐ[μ]
            μ[A n | tailStage (X := X) l] - μ[T n | tailStage (X := X) l] :=
        condExp_sub hA_int hT_int _
      filter_upwards [hT_cond n, hcond_sub] with ω hTω hsubω
      change A n ω - μ[A n | tailStage (X := X) l] ω =
        (A n ω - T n ω) - μ[A n - T n | tailStage (X := X) l] ω
      simp [Pi.sub_apply, hsubω, hTω]
    have hDiff_aesm :
        AEStronglyMeasurable (A n - T n) μ :=
      (hA_mem n).aestronglyMeasurable.sub (hT_mem n).aestronglyMeasurable
    have hcond_aesm :
        AEStronglyMeasurable (μ[A n - T n | tailStage (X := X) l]) μ :=
      (MeasureTheory.integrable_condExp (f := A n - T n)).aestronglyMeasurable
    have hcond_bound :
        eLpNorm (μ[A n - T n | tailStage (X := X) l]) 1 μ ≤ eLpNorm (A n - T n) 1 μ := by
      exact
        MeasureTheory.eLpNorm_condExp_le_eLpNorm
          (μ := μ) (m := tailStage (X := X) l) (A n - T n) le_rfl
    calc
      eLpNorm (A n - μ[A n | tailStage (X := X) l]) 1 μ =
          eLpNorm ((A n - T n) - μ[A n - T n | tailStage (X := X) l]) 1 μ := by
            exact eLpNorm_congr_ae hDiff
      _ ≤ eLpNorm (A n - T n) 1 μ +
            eLpNorm (μ[A n - T n | tailStage (X := X) l]) 1 μ := by
            exact MeasureTheory.eLpNorm_sub_le hDiff_aesm hcond_aesm (by norm_num)
      _ ≤ eLpNorm (A n - T n) 1 μ + eLpNorm (A n - T n) 1 μ := by
            gcongr
  have hResidual :
      Tendsto (fun n ↦ eLpNorm (A n - μ[A n | tailStage (X := X) l]) 1 μ) atTop (nhds 0) := by
    have hApprox' : Tendsto (fun n ↦ eLpNorm (A n - T n) 1 μ) atTop (nhds 0) := by
      have hEq :
          (fun n ↦ eLpNorm (A n - T n) 1 μ) = fun n ↦ eLpNorm (T n - A n) 1 μ := by
        funext n
        rw [MeasureTheory.eLpNorm_sub_comm]
      rw [hEq]
      exact hApprox
    have hmajorant :
        Tendsto
          (fun n ↦ eLpNorm (A n - T n) 1 μ + eLpNorm (A n - T n) 1 μ)
          atTop (nhds 0) := by
      simpa using hApprox'.add hApprox'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajorant
      (fun _ ↦ zero_le)
      (fun n ↦ hResidual_bound n)
  have hlimit := hX.exchangeableAverage_tendsto_condExp hX_meas (measurable_psi hφ_meas) hφ_int
  rcases (tendstoInLp_iff_tendsto_eLpNorm).1 hlimit.2 with ⟨_, hG_mem, hAG⟩
  have hCondAG :
      Tendsto
        (fun n ↦
          eLpNorm
            (μ[A n | tailStage (X := X) l] - μ[G | tailStage (X := X) l]) 1 μ)
        atTop (nhds 0) := by
    exact
      MeasureTheory.tendsto_eLpNorm_condExp_sub_of_tendsto_eLpNorm
        (ℱ := tailStage (X := X) l) hF_le hG_mem hA_mem hAG
  have hConst_bound :
      ∀ n,
        eLpNorm (G - μ[G | tailStage (X := X) l]) 1 μ ≤
          eLpNorm (G - A n) 1 μ +
            (eLpNorm (A n - μ[A n | tailStage (X := X) l]) 1 μ +
              eLpNorm
                (μ[A n | tailStage (X := X) l] - μ[G | tailStage (X := X) l]) 1 μ) := by
    intro n
    have hDecomp :
        ∀ᵐ ω ∂μ,
          (G - μ[G | tailStage (X := X) l]) ω =
            ((G - A n) +
              ((A n - μ[A n | tailStage (X := X) l]) +
                (μ[A n | tailStage (X := X) l] - μ[G | tailStage (X := X) l]))) ω := by
      filter_upwards [] with ω
      change G ω - μ[G | tailStage (X := X) l] ω =
        (G ω - A n ω) +
          ((A n ω - μ[A n | tailStage (X := X) l] ω) +
            (μ[A n | tailStage (X := X) l] ω - μ[G | tailStage (X := X) l] ω))
      ring_nf
    have hLeft_aesm :
        AEStronglyMeasurable (G - A n) μ :=
      hG_mem.aestronglyMeasurable.sub (hA_mem n).aestronglyMeasurable
    have hMid_aesm :
        AEStronglyMeasurable (A n - μ[A n | tailStage (X := X) l]) μ :=
      (hA_mem n).aestronglyMeasurable.sub
        (MeasureTheory.integrable_condExp (f := A n)).aestronglyMeasurable
    have hRight_aesm :
        AEStronglyMeasurable
          (μ[A n | tailStage (X := X) l] - μ[G | tailStage (X := X) l]) μ :=
      (MeasureTheory.integrable_condExp (f := A n)).aestronglyMeasurable.sub
        (MeasureTheory.integrable_condExp (f := G)).aestronglyMeasurable
    calc
      eLpNorm (G - μ[G | tailStage (X := X) l]) 1 μ =
          eLpNorm
            ((G - A n) +
              ((A n - μ[A n | tailStage (X := X) l]) +
                (μ[A n | tailStage (X := X) l] - μ[G | tailStage (X := X) l]))) 1 μ := by
            exact eLpNorm_congr_ae hDecomp
      _ ≤ eLpNorm (G - A n) 1 μ +
            eLpNorm
              ((A n - μ[A n | tailStage (X := X) l]) +
                (μ[A n | tailStage (X := X) l] - μ[G | tailStage (X := X) l])) 1 μ := by
            exact MeasureTheory.eLpNorm_add_le hLeft_aesm (hMid_aesm.add hRight_aesm) (by simp)
      _ ≤ eLpNorm (G - A n) 1 μ +
            (eLpNorm (A n - μ[A n | tailStage (X := X) l]) 1 μ +
              eLpNorm
                (μ[A n | tailStage (X := X) l] - μ[G | tailStage (X := X) l]) 1 μ) := by
            gcongr
            exact MeasureTheory.eLpNorm_add_le hMid_aesm hRight_aesm (by simp)
  have hmajorant :
      Tendsto
        (fun n ↦
          eLpNorm (G - A n) 1 μ +
            (eLpNorm (A n - μ[A n | tailStage (X := X) l]) 1 μ +
              eLpNorm
                (μ[A n | tailStage (X := X) l] - μ[G | tailStage (X := X) l]) 1 μ))
        atTop (nhds 0) := by
    have hGA : Tendsto (fun n ↦ eLpNorm (G - A n) 1 μ) atTop (nhds 0) := by
      have hEq :
          (fun n ↦ eLpNorm (G - A n) 1 μ) = fun n ↦ eLpNorm (A n - G) 1 μ := by
        funext n
        rw [MeasureTheory.eLpNorm_sub_comm]
      rw [hEq]
      exact hAG
    simpa [add_assoc] using hGA.add (hResidual.add hCondAG)
  have hconst :
      Tendsto (fun _ : ℕ ↦ eLpNorm (G - μ[G | tailStage (X := X) l]) 1 μ) atTop (nhds 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajorant
      (fun _ ↦ zero_le)
      (fun n ↦ hConst_bound n)
  have hzero :
      eLpNorm (G - μ[G | tailStage (X := X) l]) 1 μ = 0 := by
    exact tendsto_nhds_unique tendsto_const_nhds hconst
  have hsub_zero :
      G - μ[G | tailStage (X := X) l] =ᵐ[μ] 0 := by
    have hG_int : Integrable G μ := memLp_one_iff_integrable.mp hG_mem
    exact
      (eLpNorm_eq_zero_iff
        (hG_int.sub
          (MeasureTheory.integrable_condExp (f := G))).aestronglyMeasurable
        one_ne_zero).1 hzero
  filter_upwards [hsub_zero] with ω hω
  exact (sub_eq_zero.mp hω).symm

/-- The exchangeable expectation of a finite-coordinate test is fixed almost everywhere by
conditioning on the tail sigma-algebra. -/
private theorem condExp_exchangeableCondExp_tail_ae_eq_self
    (hX : IsExchangeable X μ) (hX_meas : ∀ n, Measurable (X n))
    (hφ_meas : Measurable φ) (hφ_int : Integrable (fun ω ↦ φ (fun i : Fin k ↦ X i ω)) μ) :
    μ[μ[(fun ω ↦ φ (fun i : Fin k ↦ X i ω)) | exchangeableSigmaAlgebra (Function.swap X)] |
      tailRandomVariableMeasurableSpace X] =ᵐ[μ]
      μ[(fun ω ↦ φ (fun i : Fin k ↦ X i ω)) | exchangeableSigmaAlgebra (Function.swap X)] := by
  let Xseq := Function.swap X
  let ψ : (ℕ → E) → ℝ := fun x ↦ φ (fun i : Fin k ↦ x i)
  let Y := ψ ∘ Xseq
  let G := μ[Y | exchangeableSigmaAlgebra Xseq]
  let m : ℕ → MeasurableSpace Ω := fun l ↦ tailStage (X := X) l
  have hm_le : ∀ l, m l ≤ (inferInstance : MeasurableSpace Ω) := by
    intro l
    -- each generator in the `l`th tail stage comes from a measurable coordinate.
    refine iSup_le fun i ↦ iSup_le fun hi ↦ ?_
    exact (hX_meas i).comap_le
  have hm_anti : Antitone m := tailStage_antitone (X := X)
  have hG_int : Integrable G μ := MeasureTheory.integrable_condExp (f := Y)
  have hlimit :
      Tendsto
        (fun l ↦ eLpNorm (μ[G | m l] - μ[G | ⨅ n : ℕ, m n]) 1 μ)
        atTop (nhds 0) :=
    tendsto_eLpNorm_condExp_iInf_of_antitone (μ := μ) (m := m) hm_le hm_anti hG_int
  have hconst :
      Tendsto (fun _ : ℕ ↦ eLpNorm (G - μ[G | ⨅ n : ℕ, m n]) 1 μ) atTop (nhds 0) := by
    have hEq :
        (fun l ↦ eLpNorm (μ[G | m l] - μ[G | ⨅ n : ℕ, m n]) 1 μ) =
          fun _ : ℕ ↦ eLpNorm (G - μ[G | ⨅ n : ℕ, m n]) 1 μ := by
      funext l
      -- the assumed stagewise fixed-point turns the convergence sequence into a
      -- constant one.
      refine eLpNorm_congr_ae ?_
      exact (condExp_exchangeableCondExp_tailStage_ae_eq_self
        (X := X) (μ := μ) (φ := φ) hX hX_meas hφ_meas hφ_int l).sub
        Filter.EventuallyEq.rfl
    exact hEq ▸ hlimit
  have hzero :
      eLpNorm (G - μ[G | ⨅ n : ℕ, m n]) 1 μ = 0 := by
    have hconst_self :
        Tendsto
          (fun _ : ℕ ↦ eLpNorm (G - μ[G | ⨅ n : ℕ, m n]) 1 μ)
          atTop
          (nhds (eLpNorm (G - μ[G | ⨅ n : ℕ, m n]) 1 μ)) :=
      tendsto_const_nhds
    exact tendsto_nhds_unique hconst_self hconst
  have hsub_zero :
      G - μ[G | ⨅ n : ℕ, m n] =ᵐ[μ] 0 := by
    -- vanishing `L¹` norm forces the residual to vanish almost everywhere.
    exact
      (eLpNorm_eq_zero_iff
        ((hG_int.sub (MeasureTheory.integrable_condExp (f := G))).aestronglyMeasurable)
        one_ne_zero).1 hzero
  calc
    μ[G | tailRandomVariableMeasurableSpace X] =ᵐ[μ] μ[G | ⨅ l, m l] := by
      rw [tailRandomVariableMeasurableSpace, tailMeasurableSpace_nat_eq_iInf_iSup_Ici]
    _ =ᵐ[μ] G := by
      filter_upwards [hsub_zero] with ω hω
      exact (sub_eq_zero.mp hω).symm

/-- Under a finite measure, the prefix permutation averages of a measurable finite-coordinate
test of a measurable exchangeable sequence converge almost surely and in `L¹` when the sample
test is integrable. The limit is the conditional expectation given the exchangeable sigma-algebra,
which agrees almost everywhere with the conditional expectation given the tail sigma-algebra. -/
theorem exchangeableAverage_limit_of_isExchangeable (hX : IsExchangeable X μ)
    (hX_meas : ∀ n, Measurable (X n)) (hφ_meas : Measurable φ)
    (hφ_int : Integrable (fun ω ↦ φ (fun i : Fin k ↦ X i ω)) μ) :
    μ[(fun ω ↦ φ (fun i : Fin k ↦ X i ω)) | exchangeableSigmaAlgebra (Function.swap X)] =ᵐ[μ]
        μ[(fun ω ↦ φ (fun i : Fin k ↦ X i ω)) | tailRandomVariableMeasurableSpace X] ∧
      (∀ᵐ ω ∂μ,
        Tendsto (fun n ↦ exchangeableAverage n (fun x ↦ φ (fun i : Fin k ↦ x i))
          (Function.swap X ω)) atTop
          (nhds (μ[(fun ω ↦ φ (fun i : Fin k ↦ X i ω)) | exchangeableSigmaAlgebra (Function.swap X)] ω))) ∧
      TendstoInLp 1 μ
        (fun n ↦ exchangeableAverage n (fun x ↦ φ (fun i : Fin k ↦ x i)) ∘ Function.swap X)
        μ[(fun ω ↦ φ (fun i : Fin k ↦ X i ω)) | exchangeableSigmaAlgebra (Function.swap X)] := by
  let Xseq := Function.swap X
  let ψ : (ℕ → E) → ℝ := fun x ↦ φ (fun i : Fin k ↦ x i)
  let Y := ψ ∘ Xseq
  let G := μ[Y | exchangeableSigmaAlgebra Xseq]
  obtain ⟨haeG, hLpG⟩ :=
    hX.exchangeableAverage_tendsto_condExp hX_meas (measurable_psi hφ_meas) hφ_int
  refine ⟨?_, haeG, hLpG⟩
  have htail_tower :
      μ[G | tailRandomVariableMeasurableSpace X] =ᵐ[μ]
        μ[Y | tailRandomVariableMeasurableSpace X] :=
    condExp_exchangeableCondExp_tail_ae_eq_condExp_tail
      (X := X) (μ := μ) (φ := φ) hX_meas
  have hG_tail :
      μ[G | tailRandomVariableMeasurableSpace X] =ᵐ[μ] G :=
    condExp_exchangeableCondExp_tail_ae_eq_self
      (X := X) (μ := μ) (φ := φ) hX hX_meas hφ_meas hφ_int
  -- once tail conditioning fixes `G`, the previous tower identity rewrites the
  -- tail conditional expectation of `Y` to `G`.
  calc
    G =ᵐ[μ] μ[G | tailRandomVariableMeasurableSpace X] := hG_tail.symm
    _ =ᵐ[μ] μ[Y | tailRandomVariableMeasurableSpace X] := htail_tower

/-- For a coordinatewise measurable exchangeable real sequence under a probability measure,
with integrable zeroth coordinate, conditioning that coordinate on the tail sigma-algebra
agrees almost surely with conditioning it on the exchangeable sigma-algebra. -/
theorem IsExchangeable.condExp_zero_tail_ae_eq_exchangeable
    {ν : Measure Ω} {X : ℕ → Ω → ℝ} [IsProbabilityMeasure ν]
    (hX_exchangeable : IsExchangeable X ν) (hX_meas : ∀ n, Measurable (X n))
    (hX0_integrable : Integrable (X 0) ν) :
    ν[X 0 | tailRandomVariableMeasurableSpace X] =ᵐ[ν]
      ν[X 0 | exchangeableSigmaAlgebra (Function.swap X)] := by
  let φ : (Fin 1 → ℝ) → ℝ := fun y ↦ y 0
  have hφ_meas : Measurable φ := by
    simpa [φ] using measurable_pi_apply 0
  have hφ_int : Integrable (fun ω ↦ φ (fun i ↦ X i ω)) ν := by
    simpa [φ] using hX0_integrable
  simpa using
    (exchangeableAverage_limit_of_isExchangeable hX_exchangeable hX_meas hφ_meas hφ_int).1.symm

/-- For a coordinatewise measurable exchangeable real sequence under a probability measure,
with integrable zeroth coordinate, its Cesàro prefix averages converge almost surely to the
conditional expectation of that coordinate given the exchangeable sigma-algebra. -/
theorem IsExchangeable.tendsto_ae_prefixAverage_condExp_zero
    {ν : Measure Ω} {X : ℕ → Ω → ℝ} [IsProbabilityMeasure ν]
    (hX_exchangeable : IsExchangeable X ν) (hX_meas : ∀ n, Measurable (X n))
    (hX0_integrable : Integrable (X 0) ν) :
    ∀ᵐ ω ∂ν, Tendsto (fun n ↦ Cesaro.prefixAverage X n ω) atTop
      (nhds (ν[X 0 | exchangeableSigmaAlgebra (Function.swap X)] ω)) := by
  let φ : (Fin 1 → ℝ) → ℝ := fun y ↦ y 0
  have hφ_meas : Measurable φ := by
    simpa [φ] using measurable_pi_apply 0
  have hφ_int : Integrable (fun ω ↦ φ (fun i ↦ X i ω)) ν := by
    simpa [φ] using hX0_integrable
  have h_owner :
      ∀ᵐ ω ∂ν,
        Tendsto
          (fun n ↦ exchangeableAverage n (fun y ↦ y 0) (Function.swap X ω))
          atTop (nhds (ν[X 0 | exchangeableSigmaAlgebra (Function.swap X)] ω)) := by
    simpa using
      (exchangeableAverage_limit_of_isExchangeable hX_exchangeable hX_meas hφ_meas hφ_int).2.1
  have h_owner_shift :
      ∀ᵐ ω ∂ν,
        Tendsto
          (fun n ↦ exchangeableAverage (n + 1) (fun y ↦ y 0) (Function.swap X ω))
          atTop
          (nhds (ν[X 0 | exchangeableSigmaAlgebra (Function.swap X)] ω)) := by
    filter_upwards [h_owner] with ω hω
    exact hω.comp (tendsto_add_atTop_nat 1)
  have h_bridge :
      ∀ᵐ ω ∂ν, ∀ n,
        exchangeableAverage (n + 1) (fun y ↦ y 0) (Function.swap X ω) =
          Cesaro.prefixAverage X n ω := by
    rw [ae_all_iff]
    intro n
    exact Filter.EventuallyEq.of_eq
      (exchangeableAverage_zero_comp_swap_eq_prefixAverage X n)
  filter_upwards [h_owner_shift, h_bridge] with ω hω hω_bridge
  convert hω using 1
  funext n
  exact (hω_bridge n).symm

/-- For a coordinatewise measurable exchangeable real sequence under a probability measure,
with integrable zeroth coordinate, its Cesàro prefix averages converge in the exponent-one
seminorm to the conditional expectation of that coordinate given the exchangeable sigma-algebra. -/
theorem IsExchangeable.tendsto_eLpNorm_prefixAverage_condExp_zero
    {ν : Measure Ω} {X : ℕ → Ω → ℝ} [IsProbabilityMeasure ν]
    (hX_exchangeable : IsExchangeable X ν) (hX_meas : ∀ n, Measurable (X n))
    (hX0_integrable : Integrable (X 0) ν) :
    Tendsto
      (fun n ↦
        eLpNorm
          (Cesaro.prefixAverage X n -
            ν[X 0 | exchangeableSigmaAlgebra (Function.swap X)])
          1 ν)
      atTop (nhds 0) := by
  let φ : (Fin 1 → ℝ) → ℝ := fun y ↦ y 0
  have hφ_meas : Measurable φ := by
    simpa [φ] using measurable_pi_apply 0
  have hφ_int : Integrable (fun ω ↦ φ (fun i ↦ X i ω)) ν := by
    simpa [φ] using hX0_integrable
  let G : Ω → ℝ := ν[X 0 | exchangeableSigmaAlgebra (Function.swap X)]
  change Tendsto (fun n ↦ eLpNorm (Cesaro.prefixAverage X n - G) 1 ν) atTop (nhds 0)
  have h_owner :
      Tendsto
        (fun n ↦
          eLpNorm (exchangeableAverage n (fun y ↦ y 0) ∘ Function.swap X - G) 1 ν)
        atTop (nhds 0) := by
    simpa [G] using
      (exchangeableAverage_limit_of_isExchangeable
        hX_exchangeable hX_meas hφ_meas hφ_int).2.2.tendsto_eLpNorm
  have h_owner_shift :
      Tendsto
        (fun n ↦
          eLpNorm (exchangeableAverage (n + 1) (fun y ↦ y 0) ∘ Function.swap X - G) 1 ν)
        atTop (nhds 0) := h_owner.comp (tendsto_add_atTop_nat 1)
  have h_eq :
      (fun n ↦ eLpNorm (Cesaro.prefixAverage X n - G) 1 ν) =
        fun n ↦
          eLpNorm (exchangeableAverage (n + 1) (fun y ↦ y 0) ∘ Function.swap X - G) 1 ν := by
    funext n
    rw [← exchangeableAverage_zero_comp_swap_eq_prefixAverage X n]
  rw [h_eq]
  exact h_owner_shift

/-- For a measurable exchangeable sequence under a finite measure, the integral of the absolute
error of the prefix permutation average of a measurable integrable finite-coordinate test
converges to zero relative to its exchangeable conditional expectation. -/
theorem exchangeableAverage_tendsto_integral_abs_sub_condexp_exchangeable
    (hX : IsExchangeable X μ) (hX_meas : ∀ n, Measurable (X n))
    (hφ_meas : Measurable φ) (hφ_int : Integrable (fun ω ↦ φ (fun i : Fin k ↦ X i ω)) μ) :
    Tendsto
      (fun n ↦ ∫ ω,
        |exchangeableAverage n (fun x ↦ φ (fun i : Fin k ↦ x i)) (Function.swap X ω) -
          μ[(fun ω ↦ φ (fun i : Fin k ↦ X i ω)) | exchangeableSigmaAlgebra (Function.swap X)] ω| ∂μ)
      atTop (nhds 0) := by
  let Xseq := Function.swap X
  let ψ : (ℕ → E) → ℝ := fun x ↦ φ (fun i : Fin k ↦ x i)
  let Y := ψ ∘ Xseq
  let G := μ[Y | exchangeableSigmaAlgebra Xseq]
  let fSeq : ℕ → Ω → ℝ := fun n ↦ exchangeableAverage n ψ ∘ Xseq
  have hLp : TendstoInLp 1 μ fSeq G :=
    (exchangeableAverage_limit_of_isExchangeable hX hX_meas hφ_meas hφ_int).2.2
  have hIntSub : ∀ n, Integrable (fSeq n - G) μ := by
    intro n
    exact memLp_one_iff_integrable.mp ((hLp.memLpSeq n).sub hLp.memLp)
  have hnorm :
      Tendsto (fun n ↦ (eLpNorm (fSeq n - G) 1 μ).toReal) atTop (nhds 0) := by
    -- move the `TendstoInLp` conclusion to the scalar `eLpNorm` and then pass from
    -- `ℝ≥0∞` to `ℝ` via `ENNReal.toReal` at the limit point `0`.
    simpa [Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hLp.tendsto_eLpNorm
  have hrewrite :
      (fun n ↦ (eLpNorm (fSeq n - G) 1 μ).toReal) =
        fun n ↦ ∫ ω, |exchangeableAverage n ψ (Xseq ω) - G ω| ∂μ := by
    funext n
    -- for `p = 1`, the `eLpNorm` is the integral of the norm, and on `ℝ` the norm
    -- is the absolute value.
    calc
      (eLpNorm (fSeq n - G) 1 μ).toReal =
          (ENNReal.ofReal (∫ ω, ‖(fSeq n - G) ω‖ ∂μ)).toReal := by
            rw [eLpNorm_one_eq_lintegral_enorm,
              ← ofReal_integral_norm_eq_lintegral_enorm (hIntSub n)]
      _ = ∫ ω, ‖(fSeq n - G) ω‖ ∂μ := by
            have hnonneg : 0 ≤ ∫ ω, ‖(fSeq n - G) ω‖ ∂μ := by
              exact integral_nonneg fun ω ↦ norm_nonneg _
            rw [ENNReal.toReal_ofReal hnonneg]
      _ = ∫ ω, |exchangeableAverage n ψ (Xseq ω) - G ω| ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards with ω
            simp [fSeq, Real.norm_eq_abs]
  rw [hrewrite] at hnorm
  exact hnorm
