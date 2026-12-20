/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.MonotoneConvergence
public import ReasLib.Analysis.InnerProductSpace.Chebyshev

/-!
# Intersections of nested closed convex sets

A decreasing sequence of nonempty, bounded, closed convex subsets of a real
Hilbert space has nonempty intersection. The squared norms of the projections of
the origin onto the sets form a bounded increasing sequence. Differences of
these squared norms bound the squared distances between projection points,
so the projections converge to a point belonging to every set.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces*, Chapter 3.
-/

namespace Set

universe u

open scoped InnerProductSpace

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]

private noncomputable def projectionSequence
    (C : ℕ → Set 𝓗) (h_nonempty : ∀ n, (C n).Nonempty) (h_closed : ∀ n, IsClosed (C n))
    (h_convex : ∀ n, Convex ℝ (C n)) : ℕ → 𝓗 :=
  fun n ↦
    _root_.projectionPoint (C n)
      (_root_.isChebyshev_of_nonempty_isClosed_convex (h_nonempty n) (h_closed n) (h_convex n)) 0

private noncomputable def projectionEnergy
    (C : ℕ → Set 𝓗) (h_nonempty : ∀ n, (C n).Nonempty) (h_closed : ∀ n, IsClosed (C n))
    (h_convex : ∀ n, Convex ℝ (C n)) : ℕ → ℝ :=
  fun n ↦ ‖projectionSequence C h_nonempty h_closed h_convex n‖ ^ 2

/-- A projection onto a later set lies in every earlier set of an antitone family. -/
private lemma projection_mem_of_le
    (C : ℕ → Set 𝓗) (h_nonempty : ∀ n, (C n).Nonempty) (h_closed : ∀ n, IsClosed (C n))
    (h_convex : ∀ n, Convex ℝ (C n)) (h_anti : Antitone C) {m n : ℕ} (hmn : m ≤ n) :
    projectionSequence C h_nonempty h_closed h_convex n ∈ C m := by
  -- Then the canonical projection point onto `C n` belongs to every earlier set `C m`.
  exact h_anti hmn <|
    _root_.projectionPoint_mem (C n)
      (_root_.isChebyshev_of_nonempty_isClosed_convex (h_nonempty n) (h_closed n) (h_convex n)) 0

/-- The squared norms of the projection sequence are monotone. -/
private lemma projection_norm_sq_monotone
    (C : ℕ → Set 𝓗) (h_nonempty : ∀ n, (C n).Nonempty) (h_closed : ∀ n, IsClosed (C n))
    (h_convex : ∀ n, Convex ℝ (C n)) (h_anti : Antitone C) :
    Monotone (projectionEnergy C h_nonempty h_closed h_convex) := by
  intro m n hmn
  -- The later projection is an admissible competitor for the earlier projection problem.
  have hnorm :
      dist (0 : 𝓗) (projectionSequence C h_nonempty h_closed h_convex m) ≤
        dist (0 : 𝓗) (projectionSequence C h_nonempty h_closed h_convex n) := by
    calc
      dist (0 : 𝓗) (projectionSequence C h_nonempty h_closed h_convex m) =
          Metric.infDist 0 (C m) := by
            simpa [projectionSequence] using
              (_root_.projectionPoint_isBestApproximation (C m)
                (_root_.isChebyshev_of_nonempty_isClosed_convex
                  (h_nonempty m) (h_closed m) (h_convex m)) 0).2
      _ ≤ dist (0 : 𝓗) (projectionSequence C h_nonempty h_closed h_convex n) :=
        Metric.infDist_le_dist_of_mem <|
          projection_mem_of_le C h_nonempty h_closed h_convex h_anti hmn
  -- Squaring preserves the order because both norms are nonnegative.
  dsimp [projectionEnergy]
  have hnorm' : ‖projectionSequence C h_nonempty h_closed h_convex m‖ ≤
      ‖projectionSequence C h_nonempty h_closed h_convex n‖ := by
    simpa only [dist_zero_left] using hnorm
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hnorm'

/-- The projection gap is controlled by the increase in the energy. -/
private lemma projection_gap_sq_le_of_le
    (C : ℕ → Set 𝓗) (h_nonempty : ∀ n, (C n).Nonempty) (h_closed : ∀ n, IsClosed (C n))
    (h_convex : ∀ n, Convex ℝ (C n)) (h_anti : Antitone C) {m n : ℕ} (hmn : m ≤ n) :
    ‖projectionSequence C h_nonempty h_closed h_convex n -
        projectionSequence C h_nonempty h_closed h_convex m‖ ^ 2 ≤
      projectionEnergy C h_nonempty h_closed h_convex n -
        projectionEnergy C h_nonempty h_closed h_convex m := by
  let pm := projectionSequence C h_nonempty h_closed h_convex m
  let pn := projectionSequence C h_nonempty h_closed h_convex n
  have hpn_mem : pn ∈ C m := by
    -- Nestedness places the later projection point inside the earlier set.
    simpa [pn] using projection_mem_of_le C h_nonempty h_closed h_convex h_anti hmn
  have hproj :
      pm =
        _root_.projectionPoint (C m)
          (_root_.isChebyshev_of_nonempty_isClosed_convex (h_nonempty m) (h_closed m) (h_convex m)) 0 :=
    rfl
  have hinner_nonneg : 0 ≤ ⟪pn - pm, pm⟫_ℝ := by
    -- The variational inequality for the projection of `0` gives the sign of the cross term.
    have hchar :
        pm =
            _root_.projectionPoint (C m)
              (_root_.isChebyshev_of_nonempty_isClosed_convex
                (h_nonempty m) (h_closed m) (h_convex m)) 0 ↔
          pm ∈ C m ∧ ∀ y ∈ C m, ⟪y - pm, (0 : 𝓗) - pm⟫_ℝ ≤ 0 :=
      _root_.eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos
        (_root_.isChebyshev_of_nonempty_isClosed_convex (h_nonempty m) (h_closed m) (h_convex m)) (h_convex m)
    have hineq : ⟪pn - pm, (0 : 𝓗) - pm⟫_ℝ ≤ 0 := (hchar.mp hproj).2 pn hpn_mem
    simpa only [zero_sub, inner_neg_right, neg_neg] using neg_nonneg.mpr hineq
  have hsq := norm_add_sq_real (pn - pm) pm
  have hrewrite : (pn - pm) + pm = pn := sub_add_cancel pn pm
  -- Expand `‖pn‖²` and discard the nonnegative cross term.
  rw [hrewrite] at hsq
  change ‖pn - pm‖ ^ 2 ≤ ‖pn‖ ^ 2 - ‖pm‖ ^ 2
  linarith only [hsq, hinner_nonneg]

/-- The projection sequence onto the nested sets is Cauchy. -/
private lemma projection_sequence_cauchy
    (C : ℕ → Set 𝓗) (h_nonempty : ∀ n, (C n).Nonempty) (h_bounded : ∀ n, Bornology.IsBounded (C n))
    (h_closed : ∀ n, IsClosed (C n)) (h_convex : ∀ n, Convex ℝ (C n))
    (h_anti : Antitone C) :
    CauchySeq (projectionSequence C h_nonempty h_closed h_convex) := by
  let p := projectionSequence C h_nonempty h_closed h_convex
  let s := projectionEnergy C h_nonempty h_closed h_convex
  have hs_mono : Monotone s := projection_norm_sq_monotone C h_nonempty h_closed h_convex h_anti
  obtain ⟨R, hR_pos, hR⟩ := (h_bounded 0).exists_pos_norm_le
  have hp_mem_zero : ∀ n, p n ∈ C 0 := by
    intro n
    -- Every projection lies in the first set because the family is decreasing.
    simpa [p] using projection_mem_of_le C h_nonempty h_closed h_convex h_anti (Nat.zero_le n)
  have hs_bdd : BddAbove (Set.range s) := by
    refine ⟨R ^ 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    -- Boundedness of `C 0` bounds every term of the energy sequence.
    have hpn_norm : ‖p n‖ ≤ R := hR (p n) (hp_mem_zero n)
    change ‖p n‖ ^ 2 ≤ R ^ 2
    exact (sq_le_sq₀ (norm_nonneg _) hR_pos.le).2 hpn_norm
  let L : ℝ := ⨆ n, s n
  have hs_lim : Filter.Tendsto s Filter.atTop (nhds L) := by
    -- A monotone bounded real sequence converges to its supremum.
    simpa [L] using tendsto_atTop_ciSup hs_mono hs_bdd
  have hsqrt_lim : Filter.Tendsto (fun N ↦ Real.sqrt (L - s N)) Filter.atTop (nhds 0) := by
    -- The tail energy above level `N` shrinks to zero, so its square root also tends to zero.
    have hsub_lim : Filter.Tendsto (fun N ↦ L - s N) Filter.atTop (nhds (L - L)) := by
      exact tendsto_const_nhds.sub hs_lim
    simpa only [sub_self, Real.sqrt_zero] using hsub_lim.sqrt
  refine cauchySeq_of_le_tendsto_0 (fun N ↦ Real.sqrt (L - s N)) ?_ hsqrt_lim
  intro n m N hNn hNm
  by_cases hnm : n ≤ m
  · have hgap :
        ‖p m - p n‖ ^ 2 ≤ s m - s n := by
      simpa only [p, s] using
        projection_gap_sq_le_of_le C h_nonempty h_closed h_convex h_anti hnm
    have htail_sq : ‖p m - p n‖ ^ 2 ≤ L - s N := by
      have hsNn : s N ≤ s n := hs_mono hNn
      have hsmL : s m ≤ L := le_ciSup hs_bdd m
      linarith
    -- Compare the norm with the square root of the tail energy.
    rw [dist_eq_norm, norm_sub_rev]
    exact Real.le_sqrt_of_sq_le htail_sq
  · have hmn : m ≤ n := le_of_not_ge hnm
    have hgap :
        ‖p n - p m‖ ^ 2 ≤ s n - s m := by
      simpa only [p, s] using
        projection_gap_sq_le_of_le C h_nonempty h_closed h_convex h_anti hmn
    have htail_sq : ‖p n - p m‖ ^ 2 ≤ L - s N := by
      have hsNm : s N ≤ s m := hs_mono hNm
      have hsnL : s n ≤ L := le_ciSup hs_bdd n
      linarith
    -- The symmetric estimate gives the same tail bound in the other index order.
    rw [dist_eq_norm]
    exact Real.le_sqrt_of_sq_le htail_sq

/-- A decreasing sequence of nonempty, bounded, closed, convex subsets of a real Hilbert space
has nonempty intersection. -/
public theorem nonempty_iInter_of_antitone_bounded_closed_convex
    (C : ℕ → Set 𝓗) (h_nonempty : ∀ n, (C n).Nonempty) (h_bounded : ∀ n, Bornology.IsBounded (C n))
    (h_closed : ∀ n, IsClosed (C n)) (h_convex : ∀ n, Convex ℝ (C n)) (h_anti : Antitone C) :
    (⋂ n, C n).Nonempty := by
  let p := projectionSequence C h_nonempty h_closed h_convex
  have hp_cauchy : CauchySeq p :=
    projection_sequence_cauchy C h_nonempty h_bounded h_closed h_convex h_anti
  rcases cauchySeq_tendsto_of_complete hp_cauchy with ⟨q, hq_lim⟩
  refine ⟨q, ?_⟩
  apply Set.mem_iInter.mpr
  intro n
  -- Shifting a convergent sequence preserves its limit.
  have htail_lim : Filter.Tendsto (fun k ↦ p (k + n)) Filter.atTop (nhds q) :=
    (Filter.tendsto_add_atTop_iff_nat n).2 hq_lim
  have htail_mem : ∀ k, p (k + n) ∈ C n := by
    intro k
    -- Every term of the shifted tail already lies in `C n`.
    exact projection_mem_of_le C h_nonempty h_closed h_convex h_anti (Nat.le_add_left n k)
  -- Closedness of each `C n` keeps the limit point inside that set.
  exact (h_closed n).mem_of_tendsto htail_lim (Filter.Eventually.of_forall htail_mem)

end Set
