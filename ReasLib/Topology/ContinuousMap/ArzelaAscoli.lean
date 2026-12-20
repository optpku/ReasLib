/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.ContinuousMap.Oscillation
public import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arzelà–Ascoli on the nonnegative half-line

A family of real-valued continuous paths has compact closure in the topology of
uniform convergence on compact sets if and only if its values at zero are bounded
and its common oscillation modulus on each interval `[0, N]` tends to zero as
the mesh size tends to zero.

A finite subdivision of the interval from zero to a fixed time propagates the
bound at zero to a bound on the evaluations at that time. This supplies the
pointwise compactness hypothesis for Arzelà–Ascoli.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace NNReal

/-- Every compact subset of `NNReal` is contained in some interval
`[0, N]`. -/
lemma exists_nat_Icc_superset_of_isCompact {K : Set NNReal} (hK : IsCompact K) :
    ∃ N : ℕ, K ⊆ Set.Icc (0 : NNReal) N := by
  -- Proof comment: compact subsets of the ordered space `NNReal` are bounded above, so one
  -- ceiling bound gives a single compact interval containing the whole set.
  rcases hK.bddAbove with ⟨b, hb⟩
  refine ⟨Nat.ceil (b : ℝ), ?_⟩
  intro x hx
  refine ⟨x.2, ?_⟩
  change (x : ℝ) ≤ Nat.ceil (b : ℝ)
  exact le_trans (by exact_mod_cast hb hx) (Nat.le_ceil (b : ℝ))

/-- Consecutive points in the linear subdivision differ by exactly one
mesh step. -/
private lemma dist_mul_succ_eq_step (k : ℕ) (step : NNReal) :
    dist ((k : NNReal) * step) ((((k + 1 : ℕ) : NNReal) * step)) = step := by
  -- Proof comment: swap the endpoints so the absolute value sees a nonnegative difference, then
  -- simplify the arithmetic of one extra mesh step.
  rw [dist_comm, NNReal.dist_eq, abs_of_nonneg]
  · simp [Nat.cast_add, add_mul, one_mul]
  · change 0 ≤ ((((k + 1 : ℕ) : NNReal) * step : NNReal) : ℝ) -
        ((((k : NNReal) * step : NNReal) : ℝ))
    simp [Nat.cast_add, add_mul, one_mul]

/-- Every `t ∈ [0, N]` admits a finite subdivision from `0` to `t`
whose successive mesh sizes are all `< δ`. -/
lemma exists_subdivisionChain_zero_to (N : ℕ) (t δ : NNReal)
    (ht : t ∈ Set.Icc (0 : NNReal) N) (hδ : 0 < δ) :
    ∃ m : ℕ, ∃ u : ℕ → Set.Icc (0 : NNReal) N,
      (u 0 : NNReal) = 0 ∧
      (u m : NNReal) = t ∧
      ∀ k < m, dist (u k : NNReal) (u (k + 1) : NNReal) < δ := by
  let n : ℕ := Nat.ceil ((t : ℝ) / δ)
  let m : ℕ := n + 1
  let step : NNReal := t / m
  have hm_ne : (m : NNReal) ≠ 0 := by
    dsimp [m]
    exact_mod_cast Nat.succ_ne_zero n
  have hm_mul_step : (m : NNReal) * step = t := by
    -- Proof comment: the chosen mesh is the exact linear subdivision step `t / m`.
    simpa [step, mul_comm] using (div_mul_cancel₀ t hm_ne)
  have hcover : (t : ℝ) ≤ n * δ := by
    have hdiv : (t : ℝ) / δ ≤ n := Nat.le_ceil ((t : ℝ) / δ)
    exact (div_le_iff₀ (show 0 < (δ : ℝ) by exact hδ)).mp hdiv
  have hstep_lt : step < δ := by
    -- Proof comment: using one more segment than `Nat.ceil (t / δ)` forces the subdivision mesh
    -- to be strictly smaller than `δ`.
    change (t : ℝ) / (m : ℝ) < (δ : ℝ)
    have hm_pos : 0 < (m : ℝ) := by
      dsimp [m]
      positivity
    have hδreal : 0 < (δ : ℝ) := hδ
    refine (div_lt_iff₀ hm_pos).2 ?_
    have hmul_lt : (n : ℝ) * δ < (n + 1 : ℝ) * δ := by
      have hnlt : (n : ℝ) < n + 1 := by
        exact_mod_cast Nat.lt_succ_self n
      exact mul_lt_mul_of_pos_right hnlt hδreal
    exact (lt_of_le_of_lt hcover hmul_lt).trans_eq (by
      simp [m, mul_comm])
  let u : ℕ → Set.Icc (0 : NNReal) N := fun k ↦
    ⟨(min k m : NNReal) * step, by
      refine ⟨by positivity, ?_⟩
      calc
        (min k m : NNReal) * step ≤ (m : NNReal) * step := by
          gcongr
          exact_mod_cast Nat.min_le_right k m
        _ = t := hm_mul_step
        _ ≤ N := ht.2⟩
  refine ⟨m, u, ?_, ?_, ?_⟩
  · -- Proof comment: the subdivision starts at the left endpoint `0`.
    simp [u]
  · -- Proof comment: the final subdivision point lands exactly at `t`.
    simp [u, hm_mul_step]
  · -- Proof comment: consecutive subdivision points differ by exactly one mesh step.
    intro k hk
    have hdist_lt :
        dist ((min k m : NNReal) * step) ((min (k + 1) m : NNReal) * step) < δ := by
      have hkmin : min k m = k := Nat.min_eq_left (Nat.le_of_lt hk)
      have hk1min : min (k + 1) m = k + 1 := Nat.min_eq_left (Nat.succ_le_of_lt hk)
      have hkmin' : (min k m : NNReal) = k := by
        exact_mod_cast hkmin
      have hk1min' : (min (k + 1) m : NNReal) = k + 1 := by
        exact_mod_cast hk1min
      have hdist_eq : dist ((k : NNReal) * step) ((k + 1 : NNReal) * step) = step := by
        simpa [Nat.cast_add, add_mul, one_mul] using dist_mul_succ_eq_step k step
      have hdist_min :
          dist ((min k m : NNReal) * step) ((min (k + 1) m : NNReal) * step) = step := by
        simpa [hkmin', hk1min'] using hdist_eq
      rw [hdist_min]
      exact hstep_lt
    simpa [u] using hdist_lt

end NNReal

namespace ContinuousMap

/-- Bounded time-zero evaluations plus uniform equicontinuity on
`[0, N]` imply bounded evaluations at each fixed `t ∈ [0, N]`. -/
lemma isBounded_eval_of_uniformEquicontinuousOnIcc
    (A : Set C(NNReal, ℝ)) (N : ℕ)
    (h0 : Bornology.IsBounded ((fun ω : C(NNReal, ℝ) ↦ ω 0) '' A))
    (hEq : UniformEquicontinuousOn ((↑) : A → NNReal → ℝ) (Set.Icc (0 : NNReal) N))
    {t : NNReal} (ht : t ∈ Set.Icc (0 : NNReal) N) :
    Bornology.IsBounded ((fun ω : C(NNReal, ℝ) ↦ ω t) '' A) := by
  obtain ⟨R, hR⟩ := h0.subset_closedBall (0 : ℝ)
  have hEqMetric := hEq
  rw [← uniformEquicontinuous_restrict_iff ((↑) : A → NNReal → ℝ)] at hEqMetric
  rw [Metric.uniformEquicontinuous_iff] at hEqMetric
  obtain ⟨δ₀, hδ₀Pos, hδ₀Small⟩ := hEqMetric 1 zero_lt_one
  let δ : NNReal := ⟨δ₀ / 2, by positivity⟩
  have hδPos : 0 < δ := by
    change 0 < δ₀ / 2
    positivity
  have hδLt : (δ : ℝ) < δ₀ := by
    change δ₀ / 2 < δ₀
    nlinarith
  rcases NNReal.exists_subdivisionChain_zero_to N t δ ht hδPos with ⟨m, u, hu0, hum, huStep⟩
  -- Proof comment: a single time-zero bound and the common mesh bound telescope along the
  -- subdivision chain to control every `ω t`.
  have hImageSubset : ((fun ω : C(NNReal, ℝ) ↦ ω t) '' A) ⊆ Metric.closedBall (0 : ℝ) (R + m) := by
    rintro y ⟨ω, hω, rfl⟩
    have hω0Ball : ω 0 ∈ Metric.closedBall (0 : ℝ) R := hR ⟨ω, hω, rfl⟩
    have hωBound : ∀ n ≤ m, |ω (u n)| ≤ R + n := by
      intro n hn
      induction n with
      | zero =>
        -- Proof comment: the first subdivision node is exactly `0`, so the given time-zero bound
        -- already controls the base case.
        simpa [hu0, Metric.mem_closedBall, Real.dist_eq] using hω0Ball
      | succ n ih =>
        have hnle : n ≤ m := Nat.le_of_succ_le hn
        have hprev : |ω (u n)| ≤ R + n := ih hnle
        have hmesh : dist (u n : NNReal) (u (n + 1) : NNReal) < δ := huStep n (Nat.lt_of_succ_le hn)
        have hinc : |ω (u (n + 1)) - ω (u n)| < 1 := by
          have hdist := hδ₀Small (u n) (u (n + 1)) (lt_trans hmesh hδLt) ⟨ω, hω⟩
          simpa [Real.dist_eq, abs_sub_comm] using hdist
        have hsplit : ω (u (n + 1)) = (ω (u (n + 1)) - ω (u n)) + ω (u n) := by
          ring
        rw [hsplit]
        calc
          |(ω (u (n + 1)) - ω (u n)) + ω (u n)| ≤
              |ω (u (n + 1)) - ω (u n)| + |ω (u n)| := abs_add_le _ _
          _ ≤ 1 + (R + n) := by linarith
          _ = R + ↑n + 1 := by ring
          _ = R + ↑(n + 1) := by
            simp [Nat.cast_add, add_assoc]
    have hωt : |ω t| ≤ R + m := by
      simpa [hum] using hωBound m le_rfl
    simpa [Metric.mem_closedBall, Real.dist_eq] using hωt
  exact Metric.isBounded_closedBall.subset hImageSubset

/-- Bounded time-zero evaluations and vanishing compact-interval
oscillation moduli imply the pointwise compactness input required by Arzelà--Ascoli. -/
private lemma pointwiseCompact_of_vanishing_oscillation
    (A : Set C(NNReal, ℝ))
    (h0 : Bornology.IsBounded ((fun ω : C(NNReal, ℝ) ↦ ω 0) '' A))
    (hmod : ∀ N : ℕ, Tendsto (fun δ : NNReal ↦ compactIntervalOscillationSup A N δ)
      (nhdsWithin (0 : NNReal) (Ioi 0)) (nhds (0 : ℝ≥0∞))) :
    ∀ K : Set NNReal, IsCompact K → ∀ x ∈ K, ∃ Q : Set ℝ, IsCompact Q ∧ ∀ ω ∈ A, ω x ∈ Q := by
  intro K hK x hx
  rcases NNReal.exists_nat_Icc_superset_of_isCompact hK with ⟨N, hKN⟩
  have hEqIcc :=
    uniformEquicontinuousOnIcc_of_vanishing_oscillation A N (hmod N)
  have hBound :=
    isBounded_eval_of_uniformEquicontinuousOnIcc A N h0 hEqIcc
      (hKN hx)
  obtain ⟨R, hR⟩ := hBound.subset_closedBall (0 : ℝ)
  -- Proof comment: once the evaluation image at `x` is bounded, one closed ball gives the compact
  -- witness needed by the Ascoli pointwise-compactness hypothesis.
  refine ⟨Metric.closedBall (0 : ℝ) R, isCompact_closedBall (0 : ℝ) R, ?_⟩
  intro ω hω
  exact hR ⟨ω, hω, rfl⟩

/-- Compact convergence embeds `PathSpace` as a closed subset of the
ambient `UniformOnFun` space. -/
lemma isClosedEmbedding_halfLine_toUniformOnFun :
    Topology.IsClosedEmbedding
      (UniformOnFun.ofFun {K : Set NNReal | IsCompact K} ∘
        ((↑) : C(NNReal, ℝ) → NNReal → ℝ)) := by
  -- Proof comment: use the compact-convergence embedding together with the closedness of the set
  -- of continuous functions inside `UniformOnFun`.
  refine ⟨?_, ?_⟩
  · exact (ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact
        (α := NNReal) (β := ℝ)).isEmbedding
  · change
      IsClosed
        (Set.range
          (ContinuousMap.toUniformOnFunIsCompact :
            C(NNReal, ℝ) → UniformOnFun NNReal ℝ {K : Set NNReal | IsCompact K}))
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    change
      IsClosed
        {f : UniformOnFun NNReal ℝ {K : Set NNReal | IsCompact K} |
          Continuous (UniformOnFun.toFun {K : Set NNReal | IsCompact K} f)}
    exact UniformOnFun.isClosed_setOfPred_continuous
      (𝔖 := {K : Set NNReal | IsCompact K}) (β := ℝ)
      CompactlyCoherentSpace.isCoherentWith

/-- Bounded time-zero evaluations and vanishing compact-interval
oscillation moduli imply compactness of `closure A`. -/
lemma isCompact_closure_of_vanishing_oscillation
    (A : Set C(NNReal, ℝ))
    (h0 : Bornology.IsBounded ((fun ω : C(NNReal, ℝ) ↦ ω 0) '' A))
    (hmod : ∀ N : ℕ, Tendsto (fun δ : NNReal ↦ compactIntervalOscillationSup A N δ)
      (nhdsWithin (0 : NNReal) (Ioi 0)) (nhds (0 : ℝ≥0∞))) :
    IsCompact (closure A) := by
  -- Proof comment: apply Arzelà--Ascoli with the compact cover by all compact subsets of
  -- `NNReal`, reducing each compact set to one interval `[0, N]`.
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (ι := C(NNReal, ℝ)) (X := NNReal) (α := ℝ)
    (F := ((↑) : C(NNReal, ℝ) → NNReal → ℝ))
    (𝔖 := {K : Set NNReal | IsCompact K}) ?_ isClosedEmbedding_halfLine_toUniformOnFun
    (s := A) ?_ ?_
  · intro K hK
    exact hK
  · intro K hK
    rcases NNReal.exists_nat_Icc_superset_of_isCompact hK with ⟨N, hKN⟩
    have hEqIcc :=
      uniformEquicontinuousOnIcc_of_vanishing_oscillation A N (hmod N)
    exact (hEqIcc.mono hKN).equicontinuousOn
  · intro K hK x hx
    exact pointwiseCompact_of_vanishing_oscillation
      A h0 hmod K hK x hx

/-- A family of paths is relatively compact exactly when its time-zero values are
bounded and its compact-interval oscillation moduli vanish uniformly as `δ ↓ 0`. -/
theorem isCompact_closure_iff_halfLine_oscillation (A : Set C(NNReal, ℝ)) :
    IsCompact (closure A) ↔
      Bornology.IsBounded ((fun ω : C(NNReal, ℝ) ↦ ω 0) '' A) ∧
        ∀ N : ℕ, Tendsto (fun δ : NNReal ↦ compactIntervalOscillationSup A N δ)
          (nhdsWithin (0 : NNReal) (Ioi 0)) (nhds (0 : ℝ≥0∞)) := by
  -- Proof comment: use the direct closed-embedding form of Arzelà--Ascoli on `C(NNReal, ℝ)`,
  -- reducing equicontinuity on compact sets to the interval estimates already established above.
  constructor
  · intro hCompact
    refine ⟨?_, ?_⟩
    · have hImageCompact : IsCompact ((fun ω : C(NNReal, ℝ) ↦ ω 0) '' closure A) := by
        simpa using hCompact.image (continuous_eval_const (0 : NNReal))
      -- Proof comment: the time-zero evaluation image of `A` sits inside the compact evaluation
      -- image of `closure A`, hence it is bounded as well.
      refine hImageCompact.isBounded.subset ?_
      rintro x ⟨ω, hω, rfl⟩
      exact ⟨ω, subset_closure hω, rfl⟩
    · intro N
      -- Proof comment: compactness of the ambient family gives a uniform continuity modulus on
      -- `closure A × [0, N]`, which restricts to the subfamily `A`.
      exact tendsto_oscillationSup_of_subset_isCompact (closure A) A hCompact
        subset_closure N
  · intro hA
    rcases hA with ⟨h0, hmod⟩
    exact
      isCompact_closure_of_vanishing_oscillation A h0 hmod

end ContinuousMap
