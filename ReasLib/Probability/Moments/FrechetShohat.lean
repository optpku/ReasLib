/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Moments.Convergence
public import ReasLib.Probability.Moments.Determinacy
import ReasLib.Probability.Tightness
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Fréchet–Shohat theorem

Consider real probability laws whose absolute moments of each order are
eventually finite and whose raw moments of each order converge. A second-moment
bound gives tightness on a tail, and higher even moments control the tails of
the integrals used to pass each raw moment to a weak limit. This gives a weakly
convergent subsequence whose limit realizes the limiting moments.

If those moments belong to a moment-determinate law, the whole sequence
converges weakly to that law.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 15.
-/

public section

open Filter ProbabilityTheory
open scoped ENNReal Topology ProbabilityTheory

namespace MeasureTheory.ProbabilityMeasure

/-- Under a genuine even absolute moment, the corresponding even
moment agrees with that absolute moment. -/
private lemma lintegral_abs_even_eq_moment (η : ProbabilityMeasure ℝ) (m : ℕ)
    (hInt : Integrable (fun x : ℝ ↦ |x| ^ (2 * m : ℝ)) (η : Measure ℝ)) :
    ∫⁻ x, ENNReal.ofReal (|x| ^ (2 * m : ℝ)) ∂(η : Measure ℝ) =
      ENNReal.ofReal (moment id (2 * m) (η : Measure ℝ)) := by
  have hexp_cast : (2 * m : ℝ) = ((2 * m : ℕ) : ℝ) := by
    exact_mod_cast rfl
  have hpowInt :
      Integrable (fun x : ℝ ↦ x ^ (2 * m)) (η : Measure ℝ) := by
    have hnormInt : Integrable (fun x : ℝ ↦ |x ^ (2 * m)|) (η : Measure ℝ) := by
      -- Proof comment: switch from real exponents to the natural even power before invoking the
      -- ordinary moment API.
      have hpow_eq :
          (fun x : ℝ ↦ |x| ^ (2 * m : ℝ)) = fun x : ℝ ↦ |x ^ (2 * m)| := by
        funext x
        rw [hexp_cast, Real.rpow_natCast]
        exact (abs_pow x (2 * m)).symm
      simpa [hpow_eq] using hInt
    exact
      (integrable_norm_iff
        ((continuous_pow (2 * m)).aestronglyMeasurable)).1 <| by
          simpa [Real.norm_eq_abs] using hnormInt
  have hpowNonneg : 0 ≤ᵐ[(η : Measure ℝ)] fun x : ℝ ↦ x ^ (2 * m) := by
    filter_upwards with x
    simpa [pow_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using sq_nonneg (x ^ m)
  have hMoment :
      ENNReal.ofReal (moment id (2 * m) (η : Measure ℝ)) =
        ∫⁻ x, ENNReal.ofReal (x ^ (2 * m)) ∂(η : Measure ℝ) := by
    simpa [ProbabilityTheory.moment_def] using
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hpowInt hpowNonneg)
  -- Proof comment: rewrite the even moment as a nonnegative integral and then identify the
  -- integrands pointwise through `abs_pow`.
  calc
    ∫⁻ x, ENNReal.ofReal (|x| ^ (2 * m : ℝ)) ∂(η : Measure ℝ)
        = ∫⁻ x, ENNReal.ofReal (x ^ (2 * m)) ∂(η : Measure ℝ) := by
            refine lintegral_congr_ae ?_
            filter_upwards with x
            have hxnonneg : 0 ≤ x ^ (2 * m) := by
              simpa [pow_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
                sq_nonneg (x ^ m)
            rw [hexp_cast, Real.rpow_natCast]
            simpa [abs_of_nonneg hxnonneg] using
              congrArg ENNReal.ofReal (abs_pow x (2 * m)).symm
    _ = ENNReal.ofReal (moment id (2 * m) (η : Measure ℝ)) := hMoment.symm

/-- Convergence of a real-valued moment sequence yields the eventual
bound `|moment id p (ν n)| ≤ |m p| + 1`. -/
private lemma eventually_absMoment_le_absLimit_add_one
    {ν : ℕ → ProbabilityMeasure ℝ} {m : ℕ → ℝ}
    (hm : ∀ k : ℕ, Tendsto (fun n ↦ moment id k (ν n : Measure ℝ)) atTop (𝓝 (m k)))
    (p : ℕ) :
    ∀ᶠ n in atTop, |moment id p (ν n : Measure ℝ)| ≤ |m p| + 1 := by
  -- Proof comment: place the convergent moment sequence inside the closed ball of radius `1`
  -- around its limit, then unfold the resulting distance estimate into an absolute-value bound.
  filter_upwards [(hm p).eventually (Metric.closedBall_mem_nhds (x := m p) zero_lt_one)] with n hn
  have hdist : dist (moment id p (ν n : Measure ℝ)) (m p) ≤ 1 := by
    simpa using hn
  have hdist' : |moment id p (ν n : Measure ℝ) - m p| ≤ 1 := by
    simpa [Real.dist_eq] using hdist
  calc
    |moment id p (ν n : Measure ℝ)|
        = |(moment id p (ν n : Measure ℝ) - m p) + m p| := by ring_nf
    _ ≤ |moment id p (ν n : Measure ℝ) - m p| + |m p| := abs_add_le _ _
    _ ≤ 1 + |m p| := by gcongr
    _ = |m p| + 1 := by ring

/-- Once a shifted subsequence lies in the eventual integrability
region, each even absolute moment is bounded by the fixed moment envelope `|m (2 * j)| + 1`. -/
private lemma shiftedTailEvenAbsMomentBound
    {ν : ℕ → ProbabilityMeasure ℝ} {m : ℕ → ℝ} {φ : ℕ ↪o ℕ} {j N : ℕ}
    (hN :
      ∀ b ≥ N,
        Integrable (fun x : ℝ ↦ |x| ^ (2 * j : ℝ)) (ν (φ b) : Measure ℝ) ∧
          |moment id (2 * j) (ν (φ b) : Measure ℝ)| ≤ |m (2 * j)| + 1) :
    ∀ n,
      ∫⁻ x, ENNReal.ofReal (|x| ^ (2 * j : ℝ)) ∂(ν (φ (N + n)) : Measure ℝ) ≤
        ENNReal.ofReal (|m (2 * j)| + 1) := by
  intro n
  have hn := hN (N + n) (Nat.le_add_right N n)
  have hlin_eq :
      ∫⁻ x, ENNReal.ofReal (|x| ^ (2 * j : ℝ)) ∂(ν (φ (N + n)) : Measure ℝ) =
        ENNReal.ofReal (moment id (2 * j) (ν (φ (N + n)) : Measure ℝ)) := by
    simpa using lintegral_abs_even_eq_moment (ν (φ (N + n))) j hn.1
  -- Proof comment: rewrite the even absolute moment as the corresponding ordinary moment and then
  -- apply the eventual absolute-value bound.
  rw [hlin_eq]
  exact ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _) hn.2)

/-- After shifting far enough along an extracted subsequence, every
even absolute moment of order `2 * j` is globally integrable and uniformly bounded. -/
private lemma exists_shiftedTail_evenAbsMomentControl
    {ν : ℕ → ProbabilityMeasure ℝ} {m : ℕ → ℝ}
    (hfinite :
      ∀ k : ℕ, ∀ᶠ n in atTop, Integrable (fun x : ℝ ↦ |x| ^ (k : ℝ)) (ν n : Measure ℝ))
    (hm : ∀ k : ℕ, Tendsto (fun n ↦ moment id k (ν n : Measure ℝ)) atTop (𝓝 (m k)))
    (φ : ℕ ↪o ℕ) (j : ℕ) :
    ∃ N : ℕ,
      (∀ n, Integrable (fun x : ℝ ↦ |x| ^ (2 * j : ℝ)) (ν (φ (N + n)) : Measure ℝ)) ∧
      sSup (Set.range fun n : ℕ ↦
        ∫⁻ x, ENNReal.ofReal (|x| ^ (2 * j : ℝ)) ∂(ν (φ (N + n)) : Measure ℝ)) < ⊤ := by
  obtain ⟨Nint, hNint⟩ := Filter.eventually_atTop.1 (hfinite (2 * j))
  obtain ⟨Nmom, hNmom⟩ := Filter.eventually_atTop.1
    (eventually_absMoment_le_absLimit_add_one hm (2 * j))
  let N : ℕ := max Nint Nmom
  have hN :
      ∀ b ≥ N,
        Integrable (fun x : ℝ ↦ |x| ^ (2 * j : ℝ)) (ν (φ b) : Measure ℝ) ∧
          |moment id (2 * j) (ν (φ b) : Measure ℝ)| ≤ |m (2 * j)| + 1 := by
    intro b hb
    have hφ_ge : b ≤ φ b := φ.strictMono.id_le b
    have hNint_le : Nint ≤ φ b := by
      exact le_trans (le_trans (le_max_left _ _) hb) hφ_ge
    have hNmom_le : Nmom ≤ φ b := by
      exact le_trans (le_trans (le_max_right _ _) hb) hφ_ge
    -- Proof comment: once the subsequence index is beyond `N`, the order embedding sits at an
    -- even later index of the original sequence, so both eventual properties apply there.
    refine ⟨?_, hNmom (φ b) hNmom_le⟩
    simpa [Nat.cast_mul] using hNint (φ b) hNint_le
  refine ⟨N, ?_, ?_⟩
  · -- Proof comment: the shifted tail stays inside the eventual integrability region by
    -- construction of the cutoff `N`.
    intro n
    exact (hN (N + n) (Nat.le_add_right N n)).1
  · -- Proof comment: each even absolute moment on the shifted tail equals the corresponding even
    -- ordinary moment and is bounded by the fixed finite radius `|m (2 * j)| + 1`.
    have hsup_le :
        sSup (Set.range fun n : ℕ ↦
          ∫⁻ x, ENNReal.ofReal (|x| ^ (2 * j : ℝ)) ∂(ν (φ (N + n)) : Measure ℝ)) ≤
          ENNReal.ofReal (|m (2 * j)| + 1) := by
      refine sSup_le ?_
      intro b hb
      rcases hb with ⟨n, rfl⟩
      exact shiftedTailEvenAbsMomentBound (ν := ν) (m := m) (φ := φ) (j := j) (N := N) hN n
    exact lt_of_le_of_lt hsup_le (by simp)

/-- If every natural-order absolute moment of a sequence of real probability laws is
eventually finite and the raw moment of that order converges to `m k`, there is a weakly
convergent subsequence. Its limit has finite absolute moments of every order and raw moments
`m k`. -/
theorem exists_subseq_of_tendsto_moments
    {ν : ℕ → ProbabilityMeasure ℝ} (m : ℕ → ℝ)
    (hfinite :
      ∀ k : ℕ, ∀ᶠ n in atTop, Integrable (fun x : ℝ ↦ |x| ^ (k : ℝ)) (ν n : Measure ℝ))
    (hm : ∀ k : ℕ, Tendsto (fun n ↦ moment id k (ν n : Measure ℝ)) atTop (𝓝 (m k))) :
    ∃ μ : ProbabilityMeasure ℝ,
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ |x| ^ (k : ℝ)) (μ : Measure ℝ)) ∧
        (∀ k : ℕ, moment id k (μ : Measure ℝ) = m k) ∧
        ∃ φ : ℕ ↪o ℕ, Tendsto (fun l ↦ ν (φ l)) atTop (𝓝 μ) := by
  let C2 : ℝ := |m 2| + 1
  have hMoment2Bound :
      ∀ᶠ n in atTop, |moment id 2 (ν n : Measure ℝ)| ≤ C2 := by
    -- Proof comment: reuse the generic eventual bounded-neighborhood estimate at the specific
    -- even moment order `2` needed for the tightness step.
    simpa [C2] using eventually_absMoment_le_absLimit_add_one hm 2
  have htailEvent :
      ∀ᶠ n in atTop,
        Integrable (fun x : ℝ ↦ |x| ^ (2 : ℝ)) (ν n : Measure ℝ) ∧
          |moment id 2 (ν n : Measure ℝ)| ≤ C2 := (hfinite 2).and hMoment2Bound
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 htailEvent
  let νtail : ℕ → ProbabilityMeasure ℝ := fun n ↦ ν (N + n)
  have hfirstBound :
      ∀ n, ∫⁻ x, ENNReal.ofReal |x| ∂(νtail n : Measure ℝ) ≤ 1 + ENNReal.ofReal C2 := by
    intro n
    have htail := hN (N + n) (Nat.le_add_right N n)
    have hlin2le :
        ∫⁻ x, ENNReal.ofReal (|x| ^ (2 : ℝ)) ∂(νtail n : Measure ℝ) ≤ ENNReal.ofReal C2 := by
      have hlin2eq :
          ∫⁻ x, ENNReal.ofReal (|x| ^ (2 : ℝ)) ∂(νtail n : Measure ℝ) =
            ENNReal.ofReal (moment id 2 (νtail n : Measure ℝ)) := by
        simpa using lintegral_abs_even_eq_moment (νtail n) 1 (by simpa using htail.1)
      rw [hlin2eq]
      exact ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _) htail.2)
    calc
      ∫⁻ x, ENNReal.ofReal |x| ∂(νtail n : Measure ℝ)
          ≤ 1 + ∫⁻ x, ENNReal.ofReal (|x| ^ (2 : ℝ)) ∂(νtail n : Measure ℝ) := by
              simpa using lintegral_abs_rpow_le_one_add
                (s := 1) (r := 2) (by positivity) (by norm_num) (νtail n)
      _ ≤ 1 + ENNReal.ofReal C2 := by
            gcongr
  have htight :
      IsTightMeasureSet {((η : ProbabilityMeasure ℝ) : Measure ℝ) | η ∈ Set.range νtail} := by
    change IsTightMeasureSet (ProbabilityMeasure.toMeasure '' Set.range νtail)
    exact isTightMeasureSet_of_lintegral_abs_le νtail (C := 1 + ENNReal.ofReal C2)
      (by simp) hfirstBound
  have hcomp : IsCompact (closure (Set.range νtail)) :=
    isCompact_closure_of_isTightMeasureSet (S := Set.range νtail) htight
  obtain ⟨μ, _hμmem, ψ, hψmono, hψtendsto⟩ :=
    hcomp.tendsto_subseq (x := νtail) (fun n ↦ subset_closure ⟨n, rfl⟩)
  let φ : ℕ ↪o ℕ :=
    OrderEmbedding.ofStrictMono (fun n : ℕ ↦ N + ψ n)
      (fun a b hab ↦ Nat.add_lt_add_left (hψmono hab) N)
  have hφtendsto : Tendsto (fun l ↦ ν (φ l)) atTop (𝓝 μ) := hψtendsto
  refine ⟨μ, ?_, ?_, φ, hφtendsto⟩
  · intro k
    cases k with
    | zero =>
        -- Proof comment: the zeroth absolute moment is the constant function `1`, integrable
        -- under every probability measure.
        simpa using (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (μ : Measure ℝ))
    | succ k =>
        let j : ℕ := k + 1
        obtain ⟨Nj, _hNjInt, hNjBound⟩ :=
          exists_shiftedTail_evenAbsMomentControl (ν := ν) (m := m) hfinite hm φ j
        let νj : ℕ → ProbabilityMeasure ℝ := fun n ↦ ν (φ (Nj + n))
        have hshift : Tendsto (fun n : ℕ ↦ Nj + n) atTop atTop := by
          simpa only [Nat.add_comm Nj] using tendsto_add_atTop_nat Nj
        have hνjtendsto : Tendsto νj atTop (𝓝 μ) := hφtendsto.comp hshift
        have hjPosNat : 0 < j := by
          simpa [j] using Nat.succ_pos k
        have hjPos : 0 < (j : ℝ) := by
          exact_mod_cast hjPosNat
        have hjLt : (j : ℝ) < (2 * j : ℝ) := by
          nlinarith
        let idEmb : ℕ ↪o ℕ := OrderEmbedding.ofStrictMono id (fun _ _ h ↦ h)
        -- The even-order bound holds for the full shifted tail, so use the identity subsequence.
        simpa [j, νj, idEmb] using
          (integrable_abs_rpow_of_subseq_of_bounded_moment
            (ν := νj) (μ := μ) (r := (2 * j : ℝ)) (φ := idEmb)
            hνjtendsto hNjBound (s := (j : ℝ)) hjPos hjLt)
  · intro k
    cases k with
    | zero =>
        have hmoment_zero_seq :
            Tendsto (fun n ↦ moment id 0 (ν n : Measure ℝ)) atTop (𝓝 (1 : ℝ)) := by
          -- Proof comment: every zeroth moment of a probability law is its total mass, hence `1`.
          refine Tendsto.congr' ?_ tendsto_const_nhds
          exact Eventually.of_forall fun n ↦ by
            simp [ProbabilityTheory.moment_def]
        have hm0 : m 0 = 1 := tendsto_nhds_unique (hm 0) hmoment_zero_seq
        -- Proof comment: the extracted limit law is itself a probability measure, so its zeroth
        -- moment is also `1`, which identifies it with the prescribed limit `m 0`.
        calc
          moment id 0 (μ : Measure ℝ) = 1 := by simp [ProbabilityTheory.moment_def]
          _ = m 0 := hm0.symm
    | succ k =>
        let j : ℕ := k + 1
        obtain ⟨Nj, _hNjInt, hNjBound⟩ :=
          exists_shiftedTail_evenAbsMomentControl (ν := ν) (m := m) hfinite hm φ j
        let νj : ℕ → ProbabilityMeasure ℝ := fun n ↦ ν (φ (Nj + n))
        have hshift : Tendsto (fun n : ℕ ↦ Nj + n) atTop atTop := by
          simpa only [Nat.add_comm Nj] using tendsto_add_atTop_nat Nj
        have hνjtendsto : Tendsto νj atTop (𝓝 μ) := hφtendsto.comp hshift
        have hshiftAtTop : Tendsto (fun n : ℕ ↦ φ (Nj + n)) atTop atTop :=
          φ.strictMono.tendsto_atTop.comp hshift
        have hjPosNat : 0 < j := by
          simpa [j] using Nat.succ_pos k
        have hjLt : (j : ℝ) < (2 * j : ℝ) := by
          nlinarith [show (0 : ℝ) < j by exact_mod_cast hjPosNat]
        let idEmb : ℕ ↪o ℕ := OrderEmbedding.ofStrictMono id (fun _ _ h ↦ h)
        have hmoment_tail :
            Tendsto (fun n ↦ moment id j (νj n : Measure ℝ)) atTop
              (𝓝 (moment id j (μ : Measure ℝ))) := by
          -- The even-order bound and weak convergence give convergence of the `j`th moments.
          have hidEmb (n : ℕ) : idEmb n = n := rfl
          simpa only [hidEmb] using
            (tendsto_moment_of_subseq_of_bounded_moment
              (ν := νj) (μ := μ) (r := (2 * j : ℝ)) (φ := idEmb)
              hνjtendsto hNjBound (k := j) hjPosNat hjLt)
        have hmoment_from_hm :
            Tendsto (fun n ↦ moment id j (νj n : Measure ℝ)) atTop (𝓝 (m j)) :=
          (hm j).comp hshiftAtTop
        -- Proof comment: the two limits of the same shifted moment sequence must coincide.
        simpa [j] using tendsto_nhds_unique hmoment_tail hmoment_from_hm

/-- The Fréchet–Shohat theorem. If the absolute moments of each natural order are
eventually finite and the raw moments converge to those of a moment-determinate law `μ`, then
the laws converge weakly to `μ`. The per-order integrability hypotheses ensure genuine finite
moments even with the totalized Bochner integral. -/
theorem tendsto_of_tendsto_moments_of_determinate
    {ν : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hfinite :
      ∀ k : ℕ, ∀ᶠ n in atTop, Integrable (fun x : ℝ ↦ |x| ^ (k : ℝ)) (ν n : Measure ℝ))
    (hm : ∀ k : ℕ,
      Tendsto (fun n ↦ moment id k (ν n : Measure ℝ)) atTop
        (𝓝 (moment id k (μ : Measure ℝ))))
    (hdet : Measure.IsMomentDeterminate (μ : Measure ℝ)) :
    Tendsto ν atTop (𝓝 μ) := by
  refine Filter.tendsto_of_subseq_tendsto ?_
  intro ns hns
  obtain ⟨η, hηInt, hηMom, φ, hφtendsto⟩ :=
    exists_subseq_of_tendsto_moments
      (ν := fun n ↦ ν (ns n)) (m := fun k ↦ moment id k (μ : Measure ℝ))
      (fun k ↦ hns.eventually (hfinite k)) (fun k ↦ (hm k).comp hns)
  have hηeq_measure : (η : Measure ℝ) = (μ : Measure ℝ) := by
    exact (hdet.eq_of_forall_moment_eq
      (fun k ↦ by simpa [Real.rpow_natCast] using hηInt k) (fun k ↦ (hηMom k).symm)).symm
  have hηeq : η = μ := ProbabilityMeasure.toMeasure_injective hηeq_measure
  refine ⟨φ, ?_⟩
  simpa [hηeq] using hφtendsto

end MeasureTheory.ProbabilityMeasure
