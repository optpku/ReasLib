/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.WeakConvergence
public import ReasLib.Analysis.InnerProductSpace.WeakSemicontinuity
public import ReasLib.Analysis.InverseProblems.OutputLeastSquares
public import ReasLib.Analysis.Normed.Coercive
public import ReasLib.Logic.Function.InjectiveAt
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.Convex
import ReasLib.Analysis.InnerProductSpace.WeakSequentialCompactness
import ReasLib.Analysis.Optimization.DirectMethod

/-!
# Weak subsequence convergence for output least squares

In the vanishing regularization regime, an output least-squares minimizing
sequence has a subsequence converging weakly to the true parameter. A
coercive, sequentially weakly lower semicontinuous penalty supplies the bounds
used to extract a subsequence and show that the residual tends to zero. Weak
continuity of the forward map and uniqueness of the parameter producing the
true data identify the weak limit. Global injectivity is a sufficient condition
for this uniqueness.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 6.
-/

public section

open Filter
open scoped Topology

universe u v

namespace OutputLeastSquares.MinimizingSequence

variable {Q : Type u} {Y : Type v}
variable [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {F : Q → Y} {Fn : ℕ → Q → Y} {T : ℕ → Q → ℝ}
variable {C : ℕ → Set Q} {q : ℕ → Q} {d : ℕ → Y} {J : Q → ℝ}
variable {α δ : ℕ → ℝ} {qTrue : Q}

/-- A sequentially weakly lower semicontinuous, coercive real-valued penalty on a real Hilbert
space is bounded below along a norm-bounded sequence. -/
private lemma exists_penaltyLowerBound_of_normBound
    (hJ_wlsc : weakLowerSemicontinuous J) (hJ_coercive : IsCoerciveRealFunction J)
    {R : ℝ} (hR : ∀ n, ‖q n‖ ≤ R) :
    ∃ m, ∀ n, m ≤ J (q n) := by
  -- Minimize `J` on the closed ball that contains the whole sequence.
  let s : Set Q := Metric.closedBall (0 : Q) R
  have hs_nonempty : s.Nonempty :=
    ⟨q 0, by simpa only [s, Metric.mem_closedBall, dist_zero_right] using hR 0⟩
  have hs_closed : IsClosed s := by
    simpa [s] using Metric.isClosed_closedBall
  have hs_convex : Convex ℝ s := by
    simpa [s] using convex_closedBall (0 : Q) R
  obtain ⟨qMin, _, hqMin⟩ :=
    exists_isMinOn_of_weakLowerSemicontinuous_of_coercive J hs_nonempty hs_closed hs_convex
      hJ_wlsc hJ_coercive
  refine ⟨J qMin, ?_⟩
  intro n
  -- Evaluate the minimizing property at the sequence element `q n`.
  have hq_mem : q n ∈ s := by
    simpa only [s, Metric.mem_closedBall, dist_zero_right] using hR n
  exact (isMinOn_iff.mp hqMin) (q n) hq_mem

/-- In a real Hilbert parameter space and a real inner product observation space, an output
least-squares minimizing sequence in the vanishing regularization regime has a weakly
convergent subsequence with limit `qTrue` when the penalty is sequentially weakly lower
semicontinuous and coercive and the forward map is weakly continuous and injective at `qTrue`. -/
theorem exists_strictMono_subseq_weakSeqTendsto_of_injectiveAt
    (hMin : MinimizingSequence F Fn T C q d J α δ qTrue)
    (hJ_wlsc : weakLowerSemicontinuous J)
    (hJ_coercive : IsCoerciveRealFunction J)
    (hF_weak : Continuous (WeakSpace.mapFun F))
    (h_ident : Function.InjectiveAt F qTrue) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ weakSeqTendsto (q ∘ φ) qTrue := by
  -- First combine the penalty estimate with coercivity to bound the minimizing sequence.
  have hJ_bdd :
      BddAbove (Set.range fun n ↦ J (q n)) :=
    hMin.bddAbove_penalty_range
  obtain ⟨R, hR⟩ :=
    exists_norm_le_of_coercive_of_bddAbove (J := J) (f := q) hJ_coercive hJ_bdd
  obtain ⟨φ, hφ, qStar, hqWeak⟩ :=
    exists_strictMono_subseq_weakSeqTendsto_of_bounded (f := q) ⟨R, hR⟩
  -- Recover the lower bound on `J` needed to reproduce the residual-vanishing argument.
  have hJ_lower :
      ∃ m, ∀ n, m ≤ J (q n) :=
    exists_penaltyLowerBound_of_normBound (J := J) (q := q) hJ_wlsc hJ_coercive hR
  have hResidualZero :
      Tendsto (fun n ↦ ‖F (q n) - d n‖) atTop (𝓝 0) :=
    hMin.tendsto_residual_zero_of_penalty_bddBelow hJ_lower
  have hDeltaZero : Tendsto δ atTop (𝓝 0) := by
    -- The data-error sequence is nonnegative because it is the true residual norm.
    have hDeltaNonneg : ∀ n, 0 ≤ δ n := by
      intro n
      rw [hMin.delta_eq n]
      exact norm_nonneg _
    have hSqrt : (fun n ↦ Real.sqrt (δ n ^ 2)) = δ :=
      funext fun n ↦ Real.sqrt_sq (hDeltaNonneg n)
    simpa only [hSqrt, Real.sqrt_zero] using hMin.tendsto_error_sq_zero.sqrt
  have hResidualSubseq :
      Tendsto (fun n ↦ ‖F (q (φ n)) - d (φ n)‖) atTop (𝓝 0) :=
    hResidualZero.comp hφ.tendsto_atTop
  have hDeltaSubseq :
      Tendsto (fun n ↦ δ (φ n)) atTop (𝓝 0) :=
    hDeltaZero.comp hφ.tendsto_atTop
  have hForwardNorm :
      Tendsto (fun n ↦ ‖F (q (φ n)) - F qTrue‖) atTop (𝓝 0) := by
    -- The triangle inequality compares the forward error with the residual and the data error.
    have h_upper :
        Tendsto (fun n ↦ ‖F (q (φ n)) - d (φ n)‖ + δ (φ n)) atTop (𝓝 0) :=
      by simpa using hResidualSubseq.add hDeltaSubseq
    have h_triangle :
        ∀ n, ‖F (q (φ n)) - F qTrue‖ ≤ ‖F (q (φ n)) - d (φ n)‖ + δ (φ n) := by
      intro n
      have hLast : dist (d (φ n)) (F qTrue) = δ (φ n) := by
        rw [dist_comm, dist_eq_norm, ← hMin.delta_eq]
      have h := dist_triangle (F (q (φ n))) (d (φ n)) (F qTrue)
      rw [hLast] at h
      simpa only [dist_eq_norm] using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper ?_ h_triangle
    intro n
    exact norm_nonneg _
  have hForwardStrong :
      Tendsto (fun n ↦ F (q (φ n))) atTop (𝓝 (F qTrue)) := by
    -- Norm convergence identifies the strong limit of the forward images.
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [dist_eq_norm] using hForwardNorm
  have hForwardWeakStar :
      weakSeqTendsto (fun n ↦ F (q (φ n))) (F qStar) := by
    -- Weak continuity transports the weakly convergent subsequence through `F`.
    simpa [Function.comp_def] using hF_weak.weakSeqTendsto_map hqWeak
  have hForwardWeakTrue :
      weakSeqTendsto (fun n ↦ F (q (φ n))) (F qTrue) := by
    -- Strong convergence implies weak convergence for the same subsequence.
    exact Filter.Tendsto.weakSeqTendsto hForwardStrong
  have hForwardEq : F qStar = F qTrue := by
    -- Uniqueness of limits in `WeakSpace ℝ Y` identifies the weak image limit.
    rw [weakSeqTendsto_iff] at hForwardWeakStar hForwardWeakTrue
    exact (toWeakSpace ℝ Y).injective
      (tendsto_nhds_unique hForwardWeakStar hForwardWeakTrue)
  have hqStar : qStar = qTrue :=
    h_ident.eq_of_apply_eq hForwardEq
  -- Rewrite the weak limit of the subsequence using identifiability.
  exact ⟨φ, hφ, hqStar ▸ hqWeak⟩

/-- If the penalty is sequentially weakly lower semicontinuous and coercive and the forward map
is weakly continuous and injective, a minimizing sequence in the vanishing regularization
regime has a subsequence converging weakly to `qTrue`. -/
theorem exists_strictMono_subseq_weakSeqTendsto_of_injective
    (hMin : MinimizingSequence F Fn T C q d J α δ qTrue)
    (hJ_wlsc : weakLowerSemicontinuous J)
    (hJ_coercive : IsCoerciveRealFunction J)
    (hF_weak : Continuous (WeakSpace.mapFun F))
    (hF_injective : Function.Injective F) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ weakSeqTendsto (q ∘ φ) qTrue :=
  hMin.exists_strictMono_subseq_weakSeqTendsto_of_injectiveAt hJ_wlsc hJ_coercive hF_weak
    (hF_injective.injectiveAt qTrue)

end OutputLeastSquares.MinimizingSequence
