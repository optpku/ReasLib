/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import ReasLib.Optimization.Duality.Fenchel
public import ReasLib.Optimization.Duality.PrimalDualGap
public import ReasLib.Optimization.EstimatingCertificate

/-!
# Weighted primal-dual gap certificates

The certificate is a weighted sum of inner products between sampled
subgradients and displacements to a comparison point. For normalized
nonnegative weights, the slice and aggregate inequalities bound the gap at
the weighted dual average by the supremum of this certificate over the primal
set.

Bounds on certificate suprema or attained maxima also control the primal
and dual deviations and give gap convergence when the bounds tend to zero.
A normalized linear estimating certificate supplies a related bound for
the Fenchel gap of a composite objective.
-/

noncomputable section

open scoped BigOperators
open Filter

namespace ReasLib.Optimization.Duality

universe u v

section GapFunctionCertificate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The gap-function certificate `δ_N(x) = ∑_{k=0}^N α_k ⟪g(y_k), y_k - x⟫`. -/
@[expose] public def gapFunctionCertificate {N : ℕ} (y : Fin (N + 1) → V) (α : Fin (N + 1) → ℝ)
    (g : V → V) : V → ℝ :=
  fun x ↦ dotProduct α (fun k ↦ inner ℝ (g (y k)) (y k - x))

/-- Evaluating `gapFunctionCertificate` at `x` gives the defining finite sum
`∑_{k=0}^N α_k ⟪g(y_k), y_k - x⟫`. -/
public theorem gapFunctionCertificate_apply {N : ℕ} (y : Fin (N + 1) → V)
    (α : Fin (N + 1) → ℝ) (g : V → V) (x : V) :
    gapFunctionCertificate y α g x =
      ∑ k, α k * inner ℝ (g (y k)) (y k - x) := by
  rfl

end GapFunctionCertificate

section GapFunctionCertificateBound

variable {E : Type u} {U : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [AddCommGroup U] [Module ℝ U]
variable {P : Set E} {ψ : E → U → ℝ} {g : E → E}
variable (y : ∀ N : ℕ, Fin (N + 1) → E)
variable (u : ∀ N : ℕ, Fin (N + 1) → U)
variable (α : ∀ N : ℕ, Fin (N + 1) → ℝ)
variable (r : ℕ → ℝ)

variable
    (hP_nonempty : P.Nonempty)
    (hlower_bddBelow :
      ∀ N : ℕ, BddBelow ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P))
    (hα_nonneg : ∀ N : ℕ, ∀ k, 0 ≤ α N k)
    (hα_sum_one : ∀ N : ℕ, ∑ k, α N k = 1)
    (hsubgradient_uHat :
      ∀ N : ℕ, ∀ (k : Fin (N + 1)) (x : E) (_hx : x ∈ P),
        ψ (y N k) (Finset.univ.centerMass (α N) (u N)) -
          ψ x (Finset.univ.centerMass (α N) (u N)) ≤
            inner ℝ (g (y N k)) (y N k - x))
    (haggregate :
      ∀ N : ℕ,
        dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) ≤
          ∑ k, α N k * ψ (y N k) (Finset.univ.centerMass (α N) (u N)))

include hP_nonempty hlower_bddBelow hα_nonneg hα_sum_one hsubgradient_uHat haggregate

/-- For a nonempty feasible set with a bounded-below kernel slice at each weighted dual
average, the weighted primal-dual gap is at most the supremum of the certificate image,
provided that image is bounded above. The weights are nonnegative and sum to one, the
kernel differences on the averaged slices have the stated inner-product upper bounds,
and the sampled aggregate is at most the aggregate on the same averaged slice.
The lower value is the infimum of the kernel slice over the feasible set. -/
-- Proof sketch: for fixed `N`, apply the affine minorant inequality with `u' = uHat N`, sum over
-- `k`, and use `hα_sum_one N` to rewrite the `x`-slice average as `ψ x (uHat N)`. The hypothesis
-- `hsubgradient_uHat` already supplies exactly that stagewise slice, and `haggregate` rewrites the
-- sampled dual term `hatf N` against the same `uHat N`, giving `hatf N - δ N x ≤ ψ x (uHat N)`
-- for every `x ∈ P`. Since the lower value is stated directly as
-- `sInf ((fun x ↦ ψ x (uHat N)) '' P)`, the only order side conditions needed are the localized
-- nonemptiness / bounded-below assumptions `hP_nonempty` and `hlower_bddBelow N`; taking the
-- infimum on the right and the supremum on the left yields the claimed bound.
public theorem weighted_gap_le_certificate_sSup
    (hδ_bddAbove : ∀ N, BddAbove (gapFunctionCertificate (y N) (α N) g '' P)) :
    ∀ N,
      dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) -
        sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P) ≤
          sSup (gapFunctionCertificate (y N) (α N) g '' P) := by
  let δ (n : ℕ) := gapFunctionCertificate (y n) (α n) g
  let hatf (n : ℕ) := dotProduct (α n) (fun k ↦ ψ (y n k) (u n k))
  let uHat (n : ℕ) := Finset.univ.centerMass (α n) (u n)
  let lowerValue (w : U) := sInf ((fun x ↦ ψ x w) '' P)
  intro N
  have h_pointwise_gap_le : ∀ x ∈ P, hatf N - ψ x (uHat N) ≤ δ N x := by
    intro x hx
    have h_weighted_subgradient :
        ∑ k, α N k * (ψ (y N k) (uHat N) - ψ x (uHat N)) ≤
          ∑ k, α N k * inner ℝ (g (y N k)) (y N k - x) := by
      -- Sum the stagewise slice inequalities after multiplying by the nonnegative weights.
      exact Finset.sum_le_sum (fun k _hk ↦
        mul_le_mul_of_nonneg_left (hsubgradient_uHat N k x hx) (hα_nonneg N k))
    have h_rewrite_weighted_slice :
        ∑ k, α N k * (ψ (y N k) (uHat N) - ψ x (uHat N)) =
          (∑ k, α N k * ψ (y N k) (uHat N)) - ψ x (uHat N) := by
      -- Use `∑ α_k = 1` to collapse the weighted constant slice `ψ x (uHat N)`.
      calc
        ∑ k, α N k * (ψ (y N k) (uHat N) - ψ x (uHat N)) =
            ∑ k, (α N k * ψ (y N k) (uHat N) - α N k * ψ x (uHat N)) := by
              simp [mul_sub]
        _ = (∑ k, α N k * ψ (y N k) (uHat N)) - ∑ k, α N k * ψ x (uHat N) := by
              rw [Finset.sum_sub_distrib]
        _ = (∑ k, α N k * ψ (y N k) (uHat N)) - (∑ k, α N k) * ψ x (uHat N) := by
              rw [← Finset.sum_mul]
        _ = (∑ k, α N k * ψ (y N k) (uHat N)) - ψ x (uHat N) := by
              rw [hα_sum_one N, one_mul]
    have h_uHat_slice_le :
        (∑ k, α N k * ψ (y N k) (uHat N)) - ψ x (uHat N) ≤ δ N x := by
      -- Rewrite the certificate as the weighted inner-product sum and compare termwise.
      calc
        (∑ k, α N k * ψ (y N k) (uHat N)) - ψ x (uHat N) =
            ∑ k, α N k * (ψ (y N k) (uHat N) - ψ x (uHat N)) := by
              rw [h_rewrite_weighted_slice]
        _ ≤ ∑ k, α N k * inner ℝ (g (y N k)) (y N k - x) := h_weighted_subgradient
        _ = δ N x := by
              simpa using (gapFunctionCertificate_apply (y N) (α N) g x).symm
    -- Compare the original aggregate `hatf N` with the same `uHat N` slice average.
    exact (sub_le_sub_right (haggregate N) (ψ x (uHat N))).trans h_uHat_slice_le
  have h_lower_bound :
      hatf N - sSup (δ N '' P) ≤ lowerValue (uHat N) := by
    -- Show that `hatf N - sSup (δ N '' P)` is a lower bound for the whole feasible slice.
    have h_slice_nonempty : ((fun x ↦ ψ x (uHat N)) '' P).Nonempty :=
      hP_nonempty.image _
    apply (le_csInf_iff (hlower_bddBelow N) h_slice_nonempty).2
    intro b hb
    rcases hb with ⟨x, hx, rfl⟩
    have hδ_le_sup : δ N x ≤ sSup (δ N '' P) :=
      le_csSup (hδ_bddAbove N) ⟨x, hx, rfl⟩
    exact sub_le_comm.mp ((h_pointwise_gap_le x hx).trans hδ_le_sup)
  -- Rearranging the lower-bound inequality gives the canonical gap bound.
  exact sub_le_comm.mp h_lower_bound

/-- Under the normalized nonnegative weights, averaged-slice inequalities, aggregate
comparison, and nonempty bounded-below slices, a pointwise bound `δ_N(x) ≤ r N` on the
feasible set bounds the weighted primal-dual gap by `r N`. -/
-- Proof sketch: the previous theorem gives
-- `gap N ≤ sSup (δ N '' P)`. The pointwise bound `hdelta`
-- makes `δ N '' P` bounded above by `r N`, while `hP_nonempty` supplies the needed nonempty
-- certificate image. Together these give the result by transitivity.
public theorem weighted_gap_le_of_certificate_bound
    (hdelta :
      ∀ N (x : E), (_hx : x ∈ P) → gapFunctionCertificate (y N) (α N) g x ≤ r N) :
    ∀ N,
      dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) -
        sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P) ≤ r N := by
  let δ (n : ℕ) := gapFunctionCertificate (y n) (α n) g
  have hδ_bddAbove : ∀ N, BddAbove (δ N '' P) := by
    intro N
    refine ⟨r N, ?_⟩
    intro z hz
    rcases hz with ⟨x, hx, rfl⟩
    exact hdelta N x hx
  have hδ_sup_le : ∀ N, sSup (δ N '' P) ≤ r N := by
    intro N
    refine csSup_le ?_ ?_
    · rcases hP_nonempty with ⟨x, hx⟩
      exact ⟨δ N x, ⟨x, hx, rfl⟩⟩
    · intro z hz
      rcases hz with ⟨x, hx, rfl⟩
      exact hdelta N x hx
  intro N
  exact
    (weighted_gap_le_certificate_sSup
      y u α hP_nonempty hlower_bddBelow hα_nonneg hα_sum_one hsubgradient_uHat
      haggregate hδ_bddAbove N).trans
      (hδ_sup_le N)

section IntervalConsequences

variable (fStar φStar : ℝ)
variable
    (h_primal_lower :
      ∀ N : ℕ, fStar ≤ dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)))
    (h_dual_upper_uHat :
      ∀ N : ℕ,
        sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P) ≤ φStar)
    (h_weak_duality : φStar ≤ fStar)

include h_primal_lower h_dual_upper_uHat h_weak_duality

/-- Under the averaged-slice and aggregate inequalities for normalized nonnegative
weights, the maximum of the certificate over the nonempty feasible set controls the
weighted primal-dual gap whenever the feasible kernel slice is bounded below.
With the primal and dual benchmark inequalities and weak duality, the sum of the
deviations `(hatf_N - fStar) + (φStar - inf_{x ∈ P} ψ(x, uHat_N))` lies between
zero and that gap. Here `hatf_N` is the weighted sampled kernel sum and `uHat_N`
is the weighted dual average. An upper bound `r N` on the attained maximum also
bounds the gap by `r N`. -/
-- Proof sketch: the maximum-attainment hypothesis gives
-- `sSup (δ N '' P) = δMax N` via `(hδMax N).csSup_eq`, so the previous bridge theorem yields
-- `gap N ≤ δMax N`. With `hδMax_le N`, this becomes the raw
-- gap estimate by `r N`. The primal benchmark hypothesis and the stagewise lower-value upper bound
-- `h_dual_upper_uHat N` then let one apply the shared attained-maximum interval bound directly,
-- since that owner now takes the local dual upper bound at `uHat N` as primitive input.
public theorem weighted_decomposition_mem_Icc_of_certificate_max
    (δMax : ℕ → ℝ)
    (hδMax : ∀ N, IsGreatest (gapFunctionCertificate (y N) (α N) g '' P) (δMax N))
    (hδMax_le : ∀ N, δMax N ≤ r N) :
    ∀ N,
      (dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) - fStar) +
        (φStar - sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P)) ∈
          Set.Icc 0 (dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) -
            sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P)) ∧
        dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) -
        sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P) ≤ r N := by
  let δ (n : ℕ) := gapFunctionCertificate (y n) (α n) g
  let hatf (n : ℕ) := dotProduct (α n) (fun k ↦ ψ (y n k) (u n k))
  let uHat (n : ℕ) := Finset.univ.centerMass (α n) (u n)
  let lowerValue (w : U) := sInf ((fun x ↦ ψ x w) '' P)
  let gap (n : ℕ) := hatf n - lowerValue (uHat n)
  have hδ_bddAbove : ∀ N, BddAbove (δ N '' P) := by
    intro N
    refine ⟨δMax N, ?_⟩
    intro z hz
    exact (hδMax N).2 hz
  have h_gap_le_δMax : ∀ N, gap N ≤ δMax N := by
    intro N
    rw [← (hδMax N).csSup_eq]
    exact weighted_gap_le_certificate_sSup
      y u α hP_nonempty hlower_bddBelow hα_nonneg hα_sum_one hsubgradient_uHat
      haggregate hδ_bddAbove N
  intro N
  -- Apply the shared attained-maximum interval bound, with the certificate
  -- argument supplying the raw gap bound and the attained maximum only rewriting `sSup`.
  exact decomposition_mem_Icc_and_gap_le_of_certificate_max
      (P := P) δ hatf lowerValue uHat fStar φStar r
      h_primal_lower h_dual_upper_uHat h_weak_duality
      δMax hδMax h_gap_le_δMax hδMax_le N

/-- Under the weighted averaged-slice and aggregate inequalities, the primal and dual
benchmark inequalities, and weak duality, the sum of the primal and dual deviations
lies between zero and the weighted gap. The feasible set is nonempty and its
averaged kernel slices are bounded below. If the certificate images are bounded
above and their suprema are at most `r N`, the gap is at most `r N`. -/
-- Proof sketch: combine `weighted_gap_le_certificate_sSup` with
-- `hδ_le N`, then apply the stagewise interval bound using the benchmark inequalities.
public theorem weighted_decomposition_mem_Icc_of_certificate_sSup
    (hδ_bddAbove : ∀ N, BddAbove (gapFunctionCertificate (y N) (α N) g '' P))
    (hδ_le : ∀ N, sSup (gapFunctionCertificate (y N) (α N) g '' P) ≤ r N) :
    ∀ N,
      (dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) - fStar) +
        (φStar - sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P)) ∈
          Set.Icc 0 (dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) -
            sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P)) ∧
        dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) -
        sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P) ≤ r N := by
  let δ (n : ℕ) := gapFunctionCertificate (y n) (α n) g
  let hatf (n : ℕ) := dotProduct (α n) (fun k ↦ ψ (y n k) (u n k))
  let uHat (n : ℕ) := Finset.univ.centerMass (α n) (u n)
  let lowerValue (w : U) := sInf ((fun x ↦ ψ x w) '' P)
  intro N
  -- Delegate the interval conclusion to the canonical owner once the raw gap bound is known.
  exact decomposition_mem_Icc_and_gap_le_of_certificate_sSup
      (P := P) δ hatf lowerValue uHat fStar φStar r
      h_primal_lower h_dual_upper_uHat h_weak_duality
      (weighted_gap_le_certificate_sSup
        y u α hP_nonempty hlower_bddBelow hα_nonneg hα_sum_one hsubgradient_uHat
        haggregate hδ_bddAbove)
      hδ_le N

/-- Under the weighted averaged-slice and aggregate inequalities on nonempty
bounded-below feasible slices, the benchmark inequalities and weak duality make the
weighted gap nonnegative. Pointwise bounds on the certificate give the upper bound
`r N` at every stage. -/
-- Proof sketch: apply
-- `weighted_decomposition_mem_Icc_of_certificate_sSup`
-- using the supremum bound induced by `hdelta`, then read off `0 ≤ gap N ≤ r N`.
public theorem weighted_gap_nonneg_le_of_certificate_bound
    (hdelta :
      ∀ N (x : E), (_hx : x ∈ P) → gapFunctionCertificate (y N) (α N) g x ≤ r N) :
    ∀ N,
      0 ≤ dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) -
        sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P) ∧
        dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) -
        sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P) ≤ r N := by
  let δ (n : ℕ) := gapFunctionCertificate (y n) (α n) g
  have hδ_bddAbove : ∀ N, BddAbove (δ N '' P) := by
    intro N
    refine ⟨r N, ?_⟩
    intro z hz
    rcases hz with ⟨x, hx, rfl⟩
    exact hdelta N x hx
  have hδ_le : ∀ N, sSup (δ N '' P) ≤ r N := by
    intro N
    refine csSup_le ?_ ?_
    · rcases hP_nonempty with ⟨x, hx⟩
      exact ⟨δ N x, ⟨x, hx, rfl⟩⟩
    · intro z hz
      rcases hz with ⟨x, hx, rfl⟩
      exact hdelta N x hx
  intro N
  have h_interval :=
    weighted_decomposition_mem_Icc_of_certificate_sSup
      y u α r hP_nonempty hlower_bddBelow hα_nonneg hα_sum_one hsubgradient_uHat
      haggregate fStar φStar h_primal_lower h_dual_upper_uHat h_weak_duality
      hδ_bddAbove hδ_le N
  have h_mem := Set.mem_Icc.mp h_interval.1
  refine ⟨?_, h_interval.2⟩
  exact le_trans h_mem.1 h_mem.2

/-- With normalized nonnegative weights, averaged-slice and aggregate inequalities,
nonempty bounded-below feasible slices, and the primal and dual benchmarks and weak
duality, the weighted gap tends to zero when the pointwise certificate bounds
`r N` tend to zero. -/
-- Proof sketch: the previous theorem gives
-- `0 ≤ gap N ≤ r N` for every `N`;
-- apply `squeeze_zero` together with `hr_tendsto`.
public theorem weighted_gap_tendsto_zero_of_certificate_bound
    (hdelta :
      ∀ N (x : E), (_hx : x ∈ P) → gapFunctionCertificate (y N) (α N) g x ≤ r N)
    (hr_tendsto : Tendsto r atTop (nhds 0)) :
    Tendsto (fun N ↦ dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) -
      sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P)) atTop (nhds 0) := by
  let gap (N : ℕ) := dotProduct (α N) (fun k ↦ ψ (y N k) (u N k)) -
    sInf ((fun x ↦ ψ x (Finset.univ.centerMass (α N) (u N))) '' P)
  -- Reuse the interval theorem to get the stagewise squeeze `0 ≤ gap N ≤ r N`.
  have h_gap_nonneg : ∀ N, 0 ≤ gap N := by
    intro N
    exact
      (weighted_gap_nonneg_le_of_certificate_bound
        y u α r hP_nonempty hlower_bddBelow hα_nonneg hα_sum_one hsubgradient_uHat
        haggregate fStar φStar h_primal_lower h_dual_upper_uHat h_weak_duality
        hdelta N).1
  have h_gap_le : ∀ N, gap N ≤ r N := by
    intro N
    exact
      (weighted_gap_nonneg_le_of_certificate_bound
        y u α r hP_nonempty hlower_bddBelow hα_nonneg hα_sum_one hsubgradient_uHat
        haggregate fStar φStar h_primal_lower h_dual_upper_uHat h_weak_duality
        hdelta N).2
  exact squeeze_zero h_gap_nonneg h_gap_le hr_tendsto

end IntervalConsequences

end GapFunctionCertificateBound

section WeightedLogarithmicGap

variable {E : Type u} {E₁ : Type v}
variable [AddCommGroup E] [Module ℝ E] [AddCommGroup E₁] [Module ℝ E₁]
variable {P : Set E} {Ω : Set E₁}
variable (ψ : P → {r : ℝ // 0 < r}) (u : P → E₁) (ψStar : Ω → {r : ℝ // 0 < r})
variable {k : ℕ} (x : Fin (k + 1) → P)

/-- Suppose the arithmetic mean of the primal iterates lies in `P` and the center of
mass of their dual points with inverse-`ψ` weights lies in `Ω`. If the logarithm of
the ratio of the positive dual objective value to the positive primal objective value
at these averages is at most `ellStar / Sk`, the primal value is at least the dual
value multiplied by `Real.exp (-ellStar / Sk)`. -/
public theorem primal_value_ge_of_weighted_log_gap
    (hbarx_mem : Finset.univ.centroid ℝ (fun i ↦ (x i : E)) ∈ P)
    (hbarU_mem :
      Finset.univ.centerMass (fun i ↦ (ψ (x i) : ℝ)⁻¹) (fun i ↦ u (x i)) ∈ Ω)
    {Sk ellStar : ℝ}
    (hloggap :
      ellStar / Sk ≥
        Real.log
          ((ψStar ⟨Finset.univ.centerMass (fun i ↦ (ψ (x i) : ℝ)⁻¹) (fun i ↦ u (x i)),
              hbarU_mem⟩ : ℝ) /
            (ψ ⟨Finset.univ.centroid ℝ (fun i ↦ (x i : E)), hbarx_mem⟩ : ℝ))) :
    (ψ ⟨Finset.univ.centroid ℝ (fun i ↦ (x i : E)), hbarx_mem⟩ : ℝ) ≥
      (ψStar ⟨Finset.univ.centerMass (fun i ↦ (ψ (x i) : ℝ)⁻¹) (fun i ↦ u (x i)),
        hbarU_mem⟩ : ℝ) * Real.exp (-ellStar / Sk) := by
  let dual := ψStar
    ⟨Finset.univ.centerMass (fun i ↦ (ψ (x i) : ℝ)⁻¹) (fun i ↦ u (x i)), hbarU_mem⟩
  let primal := ψ ⟨Finset.univ.centroid ℝ (fun i ↦ (x i : E)), hbarx_mem⟩
  let a : ℝ := dual
  let b : ℝ := primal
  have ha : 0 < a := dual.2
  have hb : 0 < b := primal.2
  have hratio : a / b ≤ Real.exp (ellStar / Sk) :=
    (Real.log_le_iff_le_exp (div_pos ha hb)).1 hloggap
  have hmul : a ≤ Real.exp (ellStar / Sk) * b :=
    (div_le_iff₀ hb).1 hratio
  have hexp : 0 < Real.exp (ellStar / Sk) := Real.exp_pos _
  have hdiv : a / Real.exp (ellStar / Sk) ≤ b :=
    (div_le_iff₀ hexp).2 (by simpa only [mul_comm] using hmul)
  rw [neg_div, Real.exp_neg]
  simpa only [div_eq_mul_inv] using hdiv

end WeightedLogarithmicGap

section AveragedFenchelGap

variable {E : Type u} {F : Type v}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Form the averaged dual point from the first `t` images `u (xSeq k)` with weights
`a (k + 1)`. If the normalized linear estimating certificate is below the Fenchel dual value
there and the stage-`t` primal value minus that certificate is at most `Cv_t / shiftedWeightSum a t`,
then the primal–dual gap lies in the closed interval from zero to that normalized budget. -/
public theorem averaged_fenchel_gap_mem_Icc
    (Q : Set E) (f : E → ℝ) (gradF : E → E) (ψ : Q → ℝ)
    (barF : E → EReal) (phi : F → EReal) (u : E → F)
    (xSeq : ℕ → Q) (a : ℕ → ℝ) (t : ℕ) (Cv_t : ℝ)
    (hhatℓt :
      let νt := (Finset.range t).centerMass (fun k ↦ a (k + 1)) (fun k ↦ u (xSeq k : E))
      (linearEstimatingAccuracyCertificate Q a f gradF ψ xSeq t : EReal) ≤
        fenchel_composite_dual_objective barF phi u (innerₗ F νt))
    (hcertificate :
      barF (xSeq t : E) + phi (u (xSeq t : E)) -
          (linearEstimatingAccuracyCertificate Q a f gradF ψ xSeq t : EReal) ≤
        ((Cv_t / shiftedWeightSum a t : ℝ) : EReal)) :
    let νt := (Finset.range t).centerMass (fun k ↦ a (k + 1)) (fun k ↦ u (xSeq k : E))
    barF (xSeq t : E) + phi (u (xSeq t : E)) -
        fenchel_composite_dual_objective barF phi u (innerₗ F νt) ∈
      Set.Icc 0 ((Cv_t / shiftedWeightSum a t : ℝ) : EReal) := by
  let νt := (Finset.range t).centerMass (fun k ↦ a (k + 1)) (fun k ↦ u (xSeq k : E))
  let dual := fenchel_composite_dual_objective barF phi u (innerₗ F νt)
  let primal := barF (xSeq t : E) + phi (u (xSeq t : E))
  have hcert_le_dual :
      (linearEstimatingAccuracyCertificate Q a f gradF ψ xSeq t : EReal) ≤ dual := hhatℓt
  have hweak : dual ≤ primal :=
    fenchel_composite_dual_objective_le_primal barF phi u (innerₗ F νt) (xSeq t : E)
  have hprimal_ne_bot : primal ≠ ⊥ := by
    intro hprimal_bot
    have hcert_bot :
        (linearEstimatingAccuracyCertificate Q a f gradF ψ xSeq t : EReal) ≤ ⊥ :=
      hprimal_bot ▸ hcert_le_dual.trans hweak
    simp at hcert_bot
  have hdual_ne_top : dual ≠ ⊤ := by
    intro hdual_top
    have hprimal_top : primal = ⊤ := top_le_iff.mp (hdual_top ▸ hweak)
    have hbudget : primal - (linearEstimatingAccuracyCertificate Q a f gradF ψ xSeq t : EReal) ≤
        ((Cv_t / shiftedWeightSum a t : ℝ) : EReal) := hcertificate
    simp [hprimal_top] at hbudget
  exact Set.mem_Icc.mpr
    ⟨(EReal.sub_nonneg (Or.inr hdual_ne_top) (Or.inl hprimal_ne_bot)).2 hweak,
      (EReal.sub_le_sub le_rfl hcert_le_dual).trans hcertificate⟩

end AveragedFenchelGap

end ReasLib.Optimization.Duality
