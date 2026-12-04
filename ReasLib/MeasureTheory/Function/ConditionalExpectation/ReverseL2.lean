/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.MeasureTheory.Function.ConditionalExpectation.L2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Reverse conditional expectation in L²

On a finite measure space, the conditional expectations of a
square-integrable real function along a decreasing sequence of
sub-σ-algebras converge in `L²` to the conditional expectation onto
their infimum.

The squared `L²` distance between two stages equals the increase in
mean-square error from the earlier to the later stage. The proof uses
orthogonal projections and the measurability of a subsequential limit
with respect to the infimum σ-algebra.
-/

public section

namespace MeasureTheory

open Filter ProbabilityTheory
open scoped ProbabilityTheory Topology InnerProductSpace

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ]

/-- For square-integrable input on a finite measure space, the squared `L²` distance between
two stages of reverse conditional expectation equals the increase in mean-square error from
the earlier stage to the later stage. -/
lemma condExpSqError_diff_eq_of_antitone {m : ℕ → MeasurableSpace Ω}
    (hm_le : ∀ n, m n ≤ mΩ) (hm_anti : Antitone m) {g : Ω → ℝ} (hg2 : MemLp g 2 μ)
    {n k : ℕ} (hnk : n ≤ k) :
    ∫ ω, (μ[g | m n] ω - μ[g | m k] ω) ^ 2 ∂μ =
      ∫ ω, (g ω - μ[g | m k] ω) ^ 2 ∂μ -
        ∫ ω, (g ω - μ[g | m n] ω) ^ 2 ∂μ := by
  -- Proof comment: apply the squared-error decomposition at stage `m n` with
  -- `Y = μ[g | m k]`, which is `m n`-measurable because the family is antitone.
  have hk_lp : MemLp (μ[g | m k]) 2 μ :=
    MeasureTheory.MemLp.condExp (m := m k) (p := 2) (by norm_num) hg2
  have hk_meas : Measurable[m n] (μ[g | m k]) := by
    exact (stronglyMeasurable_condExp.mono (hm_anti hnk)).measurable
  have hdecomp :=
    MeasureTheory.condExp_sq_error_decomposition (μ := μ) (hm := hm_le n) (X := g) (Y := μ[g | m k])
      hg2 hk_lp hk_meas
  linarith

/-- The mean-square conditional-expectation error increases along a
decreasing family of `σ`-algebras. -/
private lemma monotone_condExpSqError_of_antitone {m : ℕ → MeasurableSpace Ω}
    (hm_le : ∀ n, m n ≤ mΩ) (hm_anti : Antitone m) {g : Ω → ℝ} (hg2 : MemLp g 2 μ) :
    Monotone (fun n ↦ ∫ ω, (g ω - μ[g | m n] ω) ^ 2 ∂μ) := by
  -- Proof comment: the difference identity shows that the increment from stage `n` to `k`
  -- is the integral of a square, hence nonnegative.
  intro n k hnk
  have hdiff :=
    condExpSqError_diff_eq_of_antitone (μ := μ) (m := m) hm_le hm_anti hg2 (n := n) (k := k) hnk
  have hnonneg : 0 ≤ ∫ ω, (μ[g | m n] ω - μ[g | m k] ω) ^ 2 ∂μ := by
    exact integral_nonneg fun ω ↦ sq_nonneg _
  linarith

/-- Every reverse conditional-expectation stage has mean-square error
bounded above by the error at the limiting infimum `σ`-algebra. -/
private lemma condExpSqError_le_iInf_of_antitone {m : ℕ → MeasurableSpace Ω}
    (hm_le : ∀ n, m n ≤ mΩ) {g : Ω → ℝ} (hg2 : MemLp g 2 μ) (n : ℕ) :
    ∫ ω, (g ω - μ[g | m n] ω) ^ 2 ∂μ ≤
      ∫ ω, (g ω - μ[g | ⨅ n : ℕ, m n] ω) ^ 2 ∂μ := by
  -- Proof comment: the infimum conditional expectation is still `m n`-measurable, so the
  -- conditional-expectation optimality theorem compares the stage `m n` predictor with the tail predictor.
  have hiInf_lp : MemLp (μ[g | ⨅ n : ℕ, m n]) 2 μ :=
    MeasureTheory.MemLp.condExp (by norm_num) hg2
  have hiInf_meas : Measurable[m n] (μ[g | ⨅ n : ℕ, m n]) := by
    exact (stronglyMeasurable_condExp.mono (iInf_le (fun n : ℕ ↦ m n) n)).measurable
  exact
    MeasureTheory.condExp_sq_error_le (μ := μ) (hm := hm_le n) (X := g) (Y := μ[g | ⨅ n : ℕ, m n])
      hg2 hiInf_lp hiInf_meas

/-- An `L²` reverse conditional-expectation residual is the orthogonal
projection of `g` onto the orthogonal complement of the corresponding `lpMeas` subspace. -/
private lemma sub_condExp_ae_eq_starProjectionOrthogonal {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    [hm_fact : Fact (m ≤ mΩ)]
    {g : Ω → ℝ} (hg2 : MemLp g 2 μ) :
    (fun ω ↦ g ω - μ[g | m] ω) =ᵐ[μ]
      (((@lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ)ᗮ.starProjection hg2.toLp : Lp ℝ 2 μ) : Ω → ℝ) := by
  -- Proof comment: rewrite the orthogonal-complement projection as `id - P`, where `P` is the
  -- `lpMeas` projection, and then identify `P` with `condExpL2`.
  have hstar :
      (((@lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ)ᗮ.starProjection hg2.toLp : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ]
        fun ω ↦ (hg2.toLp : Ω → ℝ) ω - (condExpL2 ℝ ℝ hm hg2.toLp : Ω → ℝ) ω := by
    have hstarLp :
        ((@lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ)ᗮ.starProjection hg2.toLp : Lp ℝ 2 μ) =
          hg2.toLp - (condExpL2 ℝ ℝ hm hg2.toLp : Lp ℝ 2 μ) := by
      -- Proof comment: `condExpL2` is the orthogonal projection onto `lpMeas`, so the
      -- complementary projection is `id - condExpL2`.
      rw [Submodule.starProjection_orthogonal]
      rfl
    rw [hstarLp]
    exact Lp.coeFn_sub _ _
  have hcond : (condExpL2 ℝ ℝ hm hg2.toLp : Ω → ℝ) =ᵐ[μ] μ[g | m] :=
    hg2.condExpL2_ae_eq_condExp hm
  filter_upwards [hg2.coeFn_toLp, hstar, hcond] with ω hω hstarω hcondω
  simpa [hω, hcondω] using hstarω.symm

omit mΩ [IsFiniteMeasure μ] in
/-- The limsup of a strict-mono subsequence whose `k`-th term is
measurable with respect to the antitone stage `m (N k)` is measurable with respect to the
infimum `σ`-algebra. -/
private lemma measurable_limsup_iInf_of_antitone_subseq {m : ℕ → MeasurableSpace Ω}
    (hm_anti : Antitone m) {N : ℕ → ℕ} (hN : StrictMono N)
    {u : ℕ → Ω → ℝ} (hu : ∀ k, StronglyMeasurable[m (N k)] (u k)) :
    Measurable[⨅ n : ℕ, m n] fun ω ↦ Filter.limsup (fun k ↦ u k ω) atTop := by
  -- Proof comment: for each fixed stage `m n`, every sufficiently far subsequence term is already
  -- `m n`-measurable, so the same holds for the tail limsup; then we intersect over all stages.
  have hstage :
      ∀ n, Measurable[m n] fun ω ↦ Filter.limsup (fun k ↦ u k ω) atTop := by
    intro n
    have htail :
        ∀ k, Measurable[m n] fun ω ↦ u (k + n) ω := by
      intro k
      have hn_le : n ≤ N (k + n) := by
        exact le_trans (Nat.le_add_left n k) (hN.id_le (k + n))
      simpa using (hu (k + n)).measurable.mono (hm_anti hn_le)
    have htail_limsup :
        Measurable[m n] fun ω ↦ Filter.limsup (fun k ↦ u (k + n) ω) atTop :=
      Measurable.limsup htail
    have hshift_eq :
        (fun ω ↦ Filter.limsup (fun k ↦ u (k + n) ω) atTop) =
          fun ω ↦ Filter.limsup (fun k ↦ u k ω) atTop := by
      funext ω
      simpa using (Filter.limsup_nat_add (fun k ↦ u k ω) n)
    rw [hshift_eq] at htail_limsup
    exact htail_limsup
  intro s hs
  rw [MeasurableSpace.measurableSet_iInf]
  intro n
  exact hstage n hs

omit [IsFiniteMeasure μ] in
/-- An almost-everywhere subsequential limit along an antitone family
is almost everywhere strongly measurable with respect to the infimum `σ`-algebra. -/
private lemma aestronglyMeasurable_iInf_of_antitone_subseq_limit {m : ℕ → MeasurableSpace Ω}
    (hm_anti : Antitone m) {N : ℕ → ℕ} (hN : StrictMono N)
    {u : ℕ → Ω → ℝ} {h : Ω → ℝ}
    (hu : ∀ k, StronglyMeasurable[m (N k)] (u k))
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ u k ω) atTop (𝓝 (h ω))) :
    AEStronglyMeasurable[⨅ n : ℕ, m n] h μ := by
  -- Proof comment: the measurable representative is the limsup of the subsequence, which agrees
  -- almost everywhere with the pointwise limit on the convergence set.
  let l : Ω → ℝ := fun ω ↦ Filter.limsup (fun k ↦ u k ω) atTop
  have hl_meas : Measurable[⨅ n : ℕ, m n] l :=
    measurable_limsup_iInf_of_antitone_subseq (m := m) hm_anti hN hu
  have hl_ae : l =ᵐ[μ] h := by
    filter_upwards [ht] with ω hω
    simpa [l] using Filter.Tendsto.limsup_eq hω
  exact (hl_meas.stronglyMeasurable.aestronglyMeasurable).congr hl_ae

omit [IsFiniteMeasure μ] in
/-- An antitone family of `σ`-algebras gives an antitone family of
`L²` subspaces of almost everywhere measurable functions. -/
private lemma lpMeas_antitone {m : ℕ → MeasurableSpace Ω} (hm_anti : Antitone m) :
    Antitone (fun n : ℕ ↦ @lpMeas Ω ℝ ℝ _ _ _ (m n) mΩ 2 μ) := by
  -- Proof comment: membership in `lpMeas` is exactly `AEStronglyMeasurable`, and that property is
  -- monotone under coarsening of the measurable space.
  intro n k hnk f hf
  rw [mem_lpMeas_iff_aestronglyMeasurable] at hf ⊢
  exact hf.mono (hm_anti hnk)

omit [IsFiniteMeasure μ] in
/-- The orthogonal complements of the `L²` stage subspaces form a
monotone family, allowing projection convergence along the reverse filtration. -/
private lemma lpMeasOrthogonal_monotone {m : ℕ → MeasurableSpace Ω} (hm_anti : Antitone m) :
    Monotone (fun n : ℕ ↦ (@lpMeas Ω ℝ ℝ _ _ _ (m n) mΩ 2 μ)ᗮ) := by
  -- Proof comment: `orthogonal` reverses inclusion, so the antitone `lpMeas` family becomes a
  -- monotone family after taking orthogonal complements.
  intro n k hnk
  exact Submodule.orthogonal_le (lpMeas_antitone (μ := μ) (m := m) hm_anti hnk)

omit [IsFiniteMeasure μ] in
/-- The reverse `L²` residuals fit the monotone orthogonal-projection
template from the Hilbert-space projection API. -/
private lemma tendsto_starProjectionOrthogonal_iSup_of_antitone {m : ℕ → MeasurableSpace Ω}
    (_hm_le : ∀ n, m n ≤ mΩ) (hm_anti : Antitone m) {g : Ω → ℝ} (hg2 : MemLp g 2 μ) :
    Tendsto
      (fun n : ℕ ↦ ((@lpMeas Ω ℝ ℝ _ _ _ (m n) mΩ 2 μ)ᗮ.starProjection hg2.toLp : Lp ℝ 2 μ))
      atTop
      (𝓝
        (((⨆ n : ℕ, (@lpMeas Ω ℝ ℝ _ _ _ (m n) mΩ 2 μ)ᗮ).topologicalClosure).starProjection
          hg2.toLp)) := by
  simpa using
    (Submodule.starProjection_tendsto_closure_iSup
      (U := fun n : ℕ ↦ (@lpMeas Ω ℝ ℝ _ _ _ (m n) mΩ 2 μ)ᗮ)
      (hU := lpMeasOrthogonal_monotone (μ := μ) (m := m) hm_anti)
      (x := hg2.toLp))

omit [IsFiniteMeasure μ] in
/-- In `L²`, the squared distance between two bundled representatives
matches the integral of the squared pointwise difference. -/
private lemma lpDistSq_eq_integral_sq {f g : Lp ℝ 2 μ} {F G : Ω → ℝ}
    (hf : (f : Ω → ℝ) =ᵐ[μ] F) (hg : (g : Ω → ℝ) =ᵐ[μ] G) :
    dist f g ^ 2 = ∫ ω, (F ω - G ω) ^ 2 ∂μ := by
  rw [dist_eq_norm]
  exact L2.norm_sub_sq_eq_integral_sq hf hg

/-- The reverse conditional expectations form a Cauchy sequence in
`L²` along an antitone family of sub-`σ`-algebras. -/
private lemma cauchySeq_condExpToLp_of_antitone {m : ℕ → MeasurableSpace Ω}
    (hm_le : ∀ n, m n ≤ mΩ) (hm_anti : Antitone m) {g : Ω → ℝ} (hg2 : MemLp g 2 μ) :
    CauchySeq
      (fun n =>
        ((MeasureTheory.MemLp.condExp (m := m n) (p := 2) (by norm_num) hg2).toLp (μ[g | m n]))) := by
  let u : ℕ → Lp ℝ 2 μ := fun n =>
    ((MeasureTheory.MemLp.condExp (m := m n) (p := 2) (by norm_num) hg2).toLp (μ[g | m n]))
  let err : ℕ → ℝ := fun n => ∫ ω, (g ω - μ[g | m n] ω) ^ 2 ∂μ
  have hmono : Monotone err :=
    monotone_condExpSqError_of_antitone (μ := μ) (m := m) hm_le hm_anti hg2
  have hbdd : BddAbove (Set.range err) := by
    refine ⟨∫ ω, (g ω - μ[g | ⨅ n : ℕ, m n] ω) ^ 2 ∂μ, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact condExpSqError_le_iInf_of_antitone (μ := μ) (m := m) hm_le hg2 n
  have hErr_tendsto : Tendsto err atTop (𝓝 (sSup (Set.range err))) :=
    by
      -- Proof comment: the monotone convergence theorem is stated on `Ici 0`; rewrite that image
      -- back to the ordinary range of the sequence.
      have hErr_tendsto_Ici :
          Tendsto err atTop (𝓝 (sSup (err '' Set.Ici (0 : ℕ)))) :=
        Real.tendsto_atTop_csSup_of_monotoneOn_bddAbove_nat_Ici
          (f := err) (k := 0) (hmono.monotoneOn _) (by simpa [Set.range, Set.Ici] using hbdd)
      have hRange : err '' Set.Ici (0 : ℕ) = Set.range err := by
        ext x
        constructor
        · rintro ⟨n, -, rfl⟩
          exact ⟨n, rfl⟩
        · rintro ⟨n, rfl⟩
          exact ⟨n, Nat.zero_le n, rfl⟩
      simpa [hRange] using hErr_tendsto_Ici
  have hGap_tendsto :
      Tendsto (fun N ↦ Real.sqrt (sSup (Set.range err) - err N)) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ ↦ sSup (Set.range err)) atTop (𝓝 (sSup (Set.range err))) :=
      tendsto_const_nhds
    have hsub_tendsto : Tendsto (fun N ↦ sSup (Set.range err) - err N) atTop (𝓝 0) := by
      simpa using hconst.sub hErr_tendsto
    change Tendsto (Real.sqrt ∘ fun N ↦ sSup (Set.range err) - err N) atTop (𝓝 0)
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hsub_tendsto)
  refine
    cauchySeq_of_le_tendsto_0
      (fun N ↦ Real.sqrt (sSup (Set.range err) - err N)) ?_ hGap_tendsto
  intro n k N hNn hNk
  by_cases hnk : n ≤ k
  · have hdist_sq :
        dist (u n) (u k) ^ 2 = err k - err n := by
      -- Proof comment: convert the bundled `L²` distance back to the pointwise conditional-
      -- expectation difference and then invoke the mean-square error identity.
      have hdist_int :=
        lpDistSq_eq_integral_sq (μ := μ)
          (f := u n) (g := u k)
          ((MeasureTheory.MemLp.condExp (m := m n) (p := 2) (by norm_num) hg2).coeFn_toLp)
          ((MeasureTheory.MemLp.condExp (m := m k) (p := 2) (by norm_num) hg2).coeFn_toLp)
      simpa [u, err] using
        hdist_int.trans
          (condExpSqError_diff_eq_of_antitone (μ := μ) (m := m) hm_le hm_anti
            (n := n) (k := k) hg2 hnk)
    have hgap_nonneg : 0 ≤ sSup (Set.range err) - err N := by
      exact sub_nonneg.mpr <| le_csSup hbdd ⟨N, rfl⟩
    have hdist_sq_le : dist (u n) (u k) ^ 2 ≤ sSup (Set.range err) - err N := by
      have hk_le : err k ≤ sSup (Set.range err) := le_csSup hbdd ⟨k, rfl⟩
      have hN_le : err N ≤ err n := hmono hNn
      linarith
    exact
      (sq_le_sq₀ dist_nonneg
        (Real.sqrt_nonneg (sSup (Set.range err) - err N))).mp <|
        by
          simpa [pow_two, Real.sq_sqrt hgap_nonneg] using hdist_sq_le
  · have hkn : k ≤ n := Nat.le_of_not_ge hnk
    have hdist_sq :
        dist (u n) (u k) ^ 2 = err n - err k := by
      -- Proof comment: the same squared-error identity applies after swapping the indices.
      have hdist_int :=
        lpDistSq_eq_integral_sq (μ := μ)
          (f := u n) (g := u k)
          ((MeasureTheory.MemLp.condExp (m := m n) (p := 2) (by norm_num) hg2).coeFn_toLp)
          ((MeasureTheory.MemLp.condExp (m := m k) (p := 2) (by norm_num) hg2).coeFn_toLp)
      have hdist_int' :
          dist (u n) (u k) ^ 2 = ∫ ω, (μ[g | m k] ω - μ[g | m n] ω) ^ 2 ∂μ := by
        calc
          dist (u n) (u k) ^ 2 = ∫ ω, (μ[g | m n] ω - μ[g | m k] ω) ^ 2 ∂μ := by
            simpa [u] using hdist_int
          _ = ∫ ω, (μ[g | m k] ω - μ[g | m n] ω) ^ 2 ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [] with ω
            ring
      simpa [err] using
        hdist_int'.trans
          (condExpSqError_diff_eq_of_antitone (μ := μ) (m := m) hm_le hm_anti
            (n := k) (k := n) hg2 hkn)
    have hgap_nonneg : 0 ≤ sSup (Set.range err) - err N := by
      exact sub_nonneg.mpr <| le_csSup hbdd ⟨N, rfl⟩
    have hdist_sq_le : dist (u n) (u k) ^ 2 ≤ sSup (Set.range err) - err N := by
      have hn_le : err n ≤ sSup (Set.range err) := le_csSup hbdd ⟨n, rfl⟩
      have hN_le : err N ≤ err k := hmono hNk
      linarith
    exact
      (sq_le_sq₀ dist_nonneg
        (Real.sqrt_nonneg (sSup (Set.range err) - err N))).mp <|
        by
          simpa [pow_two, Real.sq_sqrt hgap_nonneg] using hdist_sq_le

/-- Along an antitone family, the reverse conditional expectations of
an `L²` function admit an `L²` limit representative which is almost everywhere strongly measurable
for the infimum `σ`-algebra. -/
private lemma exists_aestronglyMeasurableLpLimit_condExp_of_antitone {m : ℕ → MeasurableSpace Ω}
    (hm_le : ∀ n, m n ≤ mΩ) (hm_anti : Antitone m) {g : Ω → ℝ} (hg2 : MemLp g 2 μ) :
    ∃ h : Ω → ℝ, MemLp h 2 μ ∧ AEStronglyMeasurable[⨅ n : ℕ, m n] h μ ∧
      Tendsto (fun n ↦ eLpNorm (μ[g | m n] - h) 2 μ) atTop (𝓝 0) := by
  let u : ℕ → Lp ℝ 2 μ := fun n =>
    ((MeasureTheory.MemLp.condExp (m := m n) (p := 2) (by norm_num) hg2).toLp (μ[g | m n]))
  obtain ⟨uInf, huInf⟩ :=
    cauchySeq_tendsto_of_complete
      (cauchySeq_condExpToLp_of_antitone (μ := μ) (m := m) hm_le hm_anti hg2)
  have hnormLp : Tendsto (fun n ↦ eLpNorm (⇑(u n) - ⇑uInf) 2 μ) atTop (𝓝 0) := by
    -- Proof comment: convert the `Lp` convergence of the bundled stage sequence into function-
    -- level `L²` convergence against the concrete representative of the `Lp` limit.
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u uInf).1 huInf
  have hnorm : Tendsto (fun n ↦ eLpNorm (μ[g | m n] - (uInf : Ω → ℝ)) 2 μ) atTop (𝓝 0) := by
    -- Proof comment: rewrite the bundled stage representatives back to the conditional-
    -- expectation functions, keeping the limit in the same spelling world.
    have hEq :
        (fun n ↦ eLpNorm (μ[g | m n] - (uInf : Ω → ℝ)) 2 μ) =
          fun n ↦ eLpNorm (⇑(u n) - ⇑uInf) 2 μ := by
      funext n
      exact
        eLpNorm_congr_ae
          (((MeasureTheory.MemLp.condExp (m := m n) (p := 2) (by norm_num) hg2).coeFn_toLp).symm.sub EventuallyEq.rfl)
    simpa [hEq] using hnormLp
  have htwo_ne_zero : (2 : ENNReal) ≠ 0 := by
    norm_num
  have hInMeasure :
      TendstoInMeasure μ (fun n ↦ μ[g | m n]) atTop (uInf : Ω → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm htwo_ne_zero
      (fun n ↦ (stronglyMeasurable_condExp.mono (hm_le n)).aestronglyMeasurable)
      (Lp.aestronglyMeasurable uInf) hnorm
  obtain ⟨N, hN, hNae⟩ := MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae hInMeasure
  have hInfMeas : AEStronglyMeasurable[⨅ n : ℕ, m n] (uInf : Ω → ℝ) μ := by
    -- Proof comment: one almost-everywhere convergent subsequence is enough to transport the
    -- stage measurability down to the infimum `σ`-algebra.
    refine aestronglyMeasurable_iInf_of_antitone_subseq_limit (μ := μ) (m := m) hm_anti hN ?_ hNae
    intro k
    exact stronglyMeasurable_condExp
  exact ⟨(uInf : Ω → ℝ), Lp.memLp uInf, hInfMeas, hnorm⟩

/-- A square-integrable reverse conditional-expectation sequence
converges in `L²` to the canonical conditional expectation onto the infimum `σ`-algebra. -/
lemma tendsto_eLpNorm_two_condExp_iInf_of_antitone {m : ℕ → MeasurableSpace Ω}
    (hm_le : ∀ n, m n ≤ mΩ) (hm_anti : Antitone m) {g : Ω → ℝ} (hg2 : MemLp g 2 μ) :
    Tendsto
      (fun n ↦ eLpNorm (μ[g | m n] - μ[g | ⨅ n : ℕ, m n]) 2 μ)
      atTop (𝓝 0) := by
  obtain ⟨h, hh2, hhMeas, hconv⟩ :=
    exists_aestronglyMeasurableLpLimit_condExp_of_antitone
      (μ := μ) (m := m) hm_le hm_anti hg2
  have hiInf_le : (⨅ n : ℕ, m n) ≤ mΩ := by
    exact (iInf_le (fun n : ℕ ↦ m n) 0).trans (hm_le 0)
  -- Local instance justification (proof-local temporary data): Mathlib needs hiInf_le as a Fact to project onto the infimum-stage lpMeas subspace.
  letI : Fact ((⨅ n : ℕ, m n) ≤ mΩ) := ⟨hiInf_le⟩
  let K : Submodule ℝ (Lp ℝ 2 μ) := @lpMeas Ω ℝ ℝ _ _ _ (⨅ n : ℕ, m n) mΩ 2 μ
  -- Local instance justification (defeq pin): Unfold K to synthesize projection onto the infimum-stage lpMeas using the Fact from hiInf_le.
  letI : K.HasOrthogonalProjection := by
    dsimp [K]
    infer_instance
  let U : ℕ → Submodule ℝ (Lp ℝ 2 μ) :=
    fun n ↦ (@lpMeas Ω ℝ ℝ _ _ _ (m n) mΩ 2 μ)ᗮ
  let r : Ω → ℝ := fun ω ↦ g ω - h ω
  have hiInf_lp : MemLp (μ[g | ⨅ n : ℕ, m n]) 2 μ :=
    MeasureTheory.MemLp.condExp (by norm_num) hg2
  have hr2 : MemLp r 2 μ := hg2.sub hh2
  have hres_tendsto :
      Tendsto (fun n : ℕ ↦ ((U n).starProjection hg2.toLp : Lp ℝ 2 μ))
        atTop (𝓝 (hr2.toLp r)) := by
    -- Proof comment: rewrite the orthogonal residuals back to `g - μ[g | m n]`, then compare them
    -- with the target residual `g - h` through the already established `L²` convergence.
    let v : ℕ → Ω → ℝ := fun n ↦ (((U n).starProjection hg2.toLp : Lp ℝ 2 μ) : Ω → ℝ)
    have hv_mem : ∀ n, MemLp (v n) 2 μ := fun _ ↦ Lp.memLp _
    have hEq :
        (fun n : ℕ ↦
          eLpNorm (v n - r) 2 μ) =
          fun n ↦ eLpNorm (μ[g | m n] - h) 2 μ := by
      funext n
      calc
        eLpNorm (v n - r) 2 μ = eLpNorm (r - v n) 2 μ := by
          rw [eLpNorm_sub_comm]
        _ = eLpNorm (μ[g | m n] - h) 2 μ := by
          refine eLpNorm_congr_ae ?_
          filter_upwards
            [sub_condExp_ae_eq_starProjectionOrthogonal
              (μ := μ) (m := m n) (hm := hm_le n) (hm_fact := ⟨hm_le n⟩) hg2] with ω hω
          have hvω : v n ω = g ω - μ[g | m n] ω := hω.symm
          calc
            r ω - v n ω = (g ω - h ω) - (g ω - μ[g | m n] ω) := by
              simp [r, hvω]
            _ = μ[g | m n] ω - h ω := by ring
    have hv_tendsto :
        Tendsto (fun n ↦ (hv_mem n).toLp (v n)) atTop (𝓝 (hr2.toLp r)) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' v hv_mem r hr2).2 (by simpa [v, hEq] using hconv)
    have hv_toLp :
        (fun n ↦ (hv_mem n).toLp (v n)) =
          fun n ↦ ((U n).starProjection hg2.toLp : Lp ℝ 2 μ) := by
      funext n
      change
        (hv_mem n).toLp ((((U n).starProjection hg2.toLp : Lp ℝ 2 μ) : Ω → ℝ)) =
          ((U n).starProjection hg2.toLp : Lp ℝ 2 μ)
      exact Lp.toLp_coeFn ((U n).starProjection hg2.toLp : Lp ℝ 2 μ) (Lp.memLp _)
    simpa [hv_toLp] using hv_tendsto
  have hstar_tendsto :
      Tendsto (fun n : ℕ ↦ ((U n).starProjection hg2.toLp : Lp ℝ 2 μ))
        atTop
        (𝓝 (((⨆ n : ℕ, U n).topologicalClosure).starProjection hg2.toLp)) :=
    tendsto_starProjectionOrthogonal_iSup_of_antitone (μ := μ) (m := m) hm_le hm_anti hg2
  have hU_le : ∀ n : ℕ, U n ≤ Kᗮ := by
    intro n
    -- Proof comment: every tail-measurable `L²` function is already measurable at each stage, so
    -- the stage orthogonal complements sit inside the tail orthogonal complement.
    exact Submodule.orthogonal_le <| by
      intro f hf
      rw [mem_lpMeas_iff_aestronglyMeasurable] at hf ⊢
      exact hf.mono (iInf_le (fun n : ℕ ↦ m n) n)
  have hclosure_le : (⨆ n : ℕ, U n).topologicalClosure ≤ Kᗮ := by
    exact Submodule.topologicalClosure_minimal _ (iSup_le hU_le) K.isClosed_orthogonal
  have hz_mem :
      (((⨆ n : ℕ, U n).topologicalClosure).starProjection hg2.toLp : Lp ℝ 2 μ) ∈ Kᗮ := by
    exact hclosure_le (Submodule.coe_mem _)
  have hz_eq :
      (((⨆ n : ℕ, U n).topologicalClosure).starProjection hg2.toLp : Lp ℝ 2 μ) = hr2.toLp r := by
    exact tendsto_nhds_unique hstar_tendsto hres_tendsto
  have hr_mem : hr2.toLp r ∈ Kᗮ := by
    rw [← hz_eq]
    exact hz_mem
  have hh_mem : hh2.toLp h ∈ K := by
    -- Proof comment: bundle the measurable witness into the canonical `lpMeas` tail subspace.
    rw [mem_lpMeas_iff_aestronglyMeasurable]
    exact hhMeas.congr hh2.coeFn_toLp.symm
  have hsum : hg2.toLp g = hh2.toLp h + hr2.toLp r := by
    -- Proof comment: split the original `L²` class into its tail-measurable part and the
    -- orthogonal residual `g - h`.
    calc
      hg2.toLp g = (hh2.add hr2).toLp (h + r) := by
        refine MemLp.toLp_congr hg2 (hh2.add hr2) ?_
        filter_upwards [] with ω
        simp [r]
      _ = hh2.toLp h + hr2.toLp r := by
        rw [MemLp.toLp_add]
  have hproj :
      K.starProjection (hg2.toLp g) = hh2.toLp h :=
    Submodule.eq_starProjection_of_mem_orthogonal' hh_mem hr_mem hsum
  have hcond_toLp : hh2.toLp h = hiInf_lp.toLp (μ[g | ⨅ n : ℕ, m n]) := by
    -- Proof comment: the orthogonal projection onto the tail subspace is exactly `condExpL2`,
    -- hence the identified projection agrees with the tail conditional expectation.
    have hcondExpL2_toLp :
        (((condExpL2 ℝ ℝ hiInf_le hg2.toLp :
            @lpMeas Ω ℝ ℝ _ _ _ (⨅ n : ℕ, m n) mΩ 2 μ) : Lp ℝ 2 μ)) =
          hiInf_lp.toLp (μ[g | ⨅ n : ℕ, m n]) := by
      apply Lp.ext
      exact
        (hg2.condExpL2_ae_eq_condExp hiInf_le).trans hiInf_lp.coeFn_toLp.symm
    calc
      hh2.toLp h = K.starProjection (hg2.toLp g) := hproj.symm
      _ = (((condExpL2 ℝ ℝ hiInf_le hg2.toLp :
            @lpMeas Ω ℝ ℝ _ _ _ (⨅ n : ℕ, m n) mΩ 2 μ) : Lp ℝ 2 μ)) := rfl
      _ = hiInf_lp.toLp (μ[g | ⨅ n : ℕ, m n]) := hcondExpL2_toLp
  have hh_eq_cond :
      h =ᵐ[μ] μ[g | ⨅ n : ℕ, m n] := by
    exact (MemLp.toLp_eq_toLp_iff hh2 hiInf_lp).mp hcond_toLp
  -- Proof comment: rewrite the convergence statement through the identified canonical tail
  -- conditional expectation.
  have hEq :
      (fun n ↦ eLpNorm (μ[g | m n] - μ[g | ⨅ n : ℕ, m n]) 2 μ) =
        fun n ↦ eLpNorm (μ[g | m n] - h) 2 μ := by
    funext n
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hh_eq_cond.symm)
  simpa [hEq] using hconv

end MeasureTheory
