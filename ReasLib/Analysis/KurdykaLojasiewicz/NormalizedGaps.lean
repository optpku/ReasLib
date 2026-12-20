/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.KurdykaLojasiewicz.Limiting
public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Basic.ENNReal.Real
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Summability of normalized objective-gap decrements

Suppose positive objective gaps decrease strictly to zero along a sequence,
and each point has a limiting subgradient with a prescribed positive norm
bound. The local Kurdyka–Łojasiewicz inequality gives a neighborhood of the
base point in which consecutive gap decrements, divided by the current
norm bound, form a summable series over the visits to that neighborhood.
Concavity bounds each normalized decrement by a telescoping difference
of desingularized gaps.
-/

open Filter Set
open scoped Topology BigOperators

namespace KurdykaLojasiewicz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On the strict level window a desingularizer's
right-endpoint derivative is bounded by the secant slope. -/
private lemma desingularizerSecant {η : EReal} {φ : ℝ → ℝ}
    (hφ : KurdykaLojasiewicz.IsDesingularizingOn η φ)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (htη : (t : EReal) < η) :
    deriv φ t * (t - s) ≤ φ t - φ s := by
  have ht : 0 < t := hs.trans hst
  have hsη : (s : EReal) < η := (EReal.coe_lt_coe_iff.mpr hst).trans htη
  have hdt := differentiableAt_of_deriv_ne_zero (hφ.deriv_pos ht htη).ne'
  have hconcave : ConcaveOn ℝ {r : ℝ | 0 ≤ r ∧ (r : EReal) < η} φ := by
    unfold IsDesingularizingOn at hφ
    exact hφ.2.2.2.1
  have hsec := hconcave.deriv_le_slope ⟨hs.le, hsη⟩ ⟨ht.le, htη⟩ hst hdt
  rw [slope_def_field] at hsec
  exact (le_div_iff₀ (sub_pos.mpr hst)).mp hsec

/-- The KL inequality bounds the product of the
desingularizer derivative and any upper bound on a limiting subgradient norm. -/
private lemma oneLeDerivMulOfKL {f : E → ℝ} {y v : E} {d a : ℝ}
    (hv : v ∈ Subdifferential.limiting (fun z ↦ (f z : EReal)) y)
    (hva : ‖v‖ ≤ a) (hd : 0 ≤ d)
    (hkl : 1 ≤ ENNReal.ofReal d *
      Metric.infEDist 0 (Subdifferential.limiting (fun z ↦ (f z : EReal)) y)) :
    1 ≤ d * a := by
  -- Compare the extended distance with the distance to this particular subgradient.
  have hvdist : Metric.infEDist 0 (Subdifferential.limiting (fun z ↦ (f z : EReal)) y) ≤
      ENNReal.ofReal a := by
    refine (Metric.infEDist_le_edist_of_mem hv).trans ?_
    rw [edist_dist, dist_zero_left]
    exact ENNReal.ofReal_le_ofReal hva
  apply ENNReal.one_le_ofReal.mp
  rw [ENNReal.ofReal_mul hd]
  exact hkl.trans (mul_le_mul_right hvdist _)

/-- Under the Kurdyka–Łojasiewicz inequality at `x₀`, suppose the positive objective gaps
along `p` decrease strictly to zero and `a n > 0` bounds the norm of a limiting subgradient
at `p n`. On a neighborhood of `x₀`, the consecutive gap decrements divided by `a n`
are summable over the indices whose points lie in that neighborhood. -/
public theorem AtWith.exists_summable_normalized_gaps {f : E → ℝ} {x₀ : E} {φ : ℝ → ℝ}
    (hkl : KurdykaLojasiewicz.AtWith (fun x ↦ (f x : EReal)) x₀ φ)
    {p v : ℕ → E} {t a : ℕ → ℝ} (ht : ∀ n, t n = f (p n) - f x₀)
    (hpos : ∀ n, 0 < t n) (hdesc : ∀ n, t (n + 1) < t n)
    (hlim : Tendsto t atTop (𝓝 0)) (ha : ∀ n, 0 < a n)
    (hv : ∀ n, v n ∈ Subdifferential.limiting (fun x ↦ (f x : EReal)) (p n))
    (hnorm : ∀ n, ‖v n‖ ≤ a n) :
    ∃ U ∈ 𝓝 x₀,
      Summable ((p ⁻¹' U).indicator fun n ↦ (t n - t (n + 1)) / a n) := by
  -- After a finite prefix both endpoints of each secant are in the KL window.
  obtain ⟨η, U, hη, hU, hφ, hpoint⟩ := hkl.exists_neighborhood
  have hcoe : Tendsto (fun n ↦ (t n : EReal)) atTop (𝓝 (0 : EReal)) := by
    simpa only [EReal.coe_zero, Function.comp_def] using
      continuous_coe_real_ereal.continuousAt.tendsto.comp hlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcoe.eventually (gt_mem_nhds hη))
  have hstep (n : ℕ) (hn : N ≤ n) :
      ((p ⁻¹' U).indicator fun k ↦ (t k - t (k + 1)) / a k) n ≤
        φ (t n) - φ (t (n + 1)) := by
    have hηn : (t n : EReal) < η := hN n hn
    have hd : 0 < deriv φ (t n) := hφ.deriv_pos (hpos n) hηn
    have hsec := desingularizerSecant hφ (hpos (n + 1)) (hdesc n) hηn
    by_cases hmem : p n ∈ U
    · have hb := hpoint (p n) hmem (EReal.coe_ne_bot _) (EReal.coe_lt_top _)
      simp only [EReal.toReal_coe, ← ht n] at hb
      have hprod := oneLeDerivMulOfKL (hv n) (hnorm n) hd.le (hb (hpos n) hηn)
      rw [indicator_of_mem (mem_preimage.mpr hmem)]
      have hi : 1 / a n ≤ deriv φ (t n) := (div_le_iff₀ (ha n)).mpr hprod
      rw [div_eq_mul_one_div]
      exact (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr (hdesc n).le)).trans
        ((mul_comm _ _).le.trans hsec)
    · rw [indicator_of_notMem (fun hm ↦ hmem (mem_preimage.mp hm))]
      exact (mul_nonneg hd.le (sub_nonneg.mpr (hdesc n).le)).trans hsec
  -- Sum the secant bounds; nonnegativity of the final value bounds the telescope.
  refine ⟨U, hU, (summable_nat_add_iff N).mp ?_⟩
  refine summable_of_sum_range_le (fun n ↦ ?_) (c := φ (t N)) (fun k ↦ ?_)
  · exact indicator_nonneg (fun i _ ↦ div_nonneg (sub_nonneg.mpr (hdesc i).le) (ha i).le) _
  · calc
      _ ≤ ∑ n ∈ Finset.range k, (φ (t (n + N)) - φ (t (n + 1 + N))) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        simpa only [Nat.add_right_comm] using hstep (n + N) (Nat.le_add_left N n)
      _ ≤ φ (t N) := by
        unfold IsDesingularizingOn at hφ
        have hend := hφ.2.1 _ ⟨(hpos (k + N)).le, hN _ (Nat.le_add_left N k)⟩
        rw [Finset.sum_range_sub' (fun n ↦ φ (t (n + N))), zero_add]
        exact sub_le_self _ hend

end KurdykaLojasiewicz
