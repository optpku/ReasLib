/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Asymptotic equivalence and bounds for shifted tails

Asymptotically equivalent real sequences have asymptotically equivalent
shifted tail sums when the comparison sequence is summable and eventually
positive. The proof sums the pointwise little-o remainder over each tail.

For a sequence in a normed additive group with summable norms, a
summable pointwise majorant bounds the norm of each shifted tail by
the corresponding majorant tail. The module also gives the bounds
for a constant multiple of a comparison sequence or of its powers.
-/

public section

open Filter
open scoped Asymptotics

namespace Asymptotics.IsEquivalent

/-- Shifted tail summation preserves little-o estimates whose summable comparison sequence is
eventually nonnegative. -/
private lemma natTail_isLittleO {f g : ℕ → ℝ} (hfg : f =o[atTop] g) (hg : Summable g)
    (hg_nonneg : ∀ᶠ n in atTop, 0 ≤ g n) :
    (fun j : ℕ ↦ ∑' k : ℕ, f (j + k)) =o[atTop] (fun j : ℕ ↦ ∑' k : ℕ, g (j + k)) := by
  -- Choose one threshold supporting both the little-o bound and nonnegativity.
  refine IsLittleO.of_bound fun c hc ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hfg.bound hc).and hg_nonneg)
  filter_upwards [eventually_ge_atTop N] with j hj
  -- Every term in the tail lies beyond the common threshold.
  have hgj_nonneg (k : ℕ) : 0 ≤ g (j + k) := by
    exact (hN (j + k) (hj.trans (Nat.le_add_right j k))).2
  have hfg_bound (k : ℕ) : ‖f (j + k)‖ ≤ c * g (j + k) := by
    calc
      ‖f (j + k)‖ ≤ c * ‖g (j + k)‖ :=
        (hN (j + k) (hj.trans (Nat.le_add_right j k))).1
      _ = c * g (j + k) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (hgj_nonneg k)]
  have hgj : Summable (fun k : ℕ ↦ g (j + k)) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff j).2 hg
  -- Sum the pointwise majorization and identify the norm of the nonnegative tail.
  calc
    ‖∑' k : ℕ, f (j + k)‖ ≤ c * ∑' k : ℕ, g (j + k) :=
      tsum_of_norm_bounded (hgj.hasSum.mul_left c) hfg_bound
    _ = c * ‖∑' k : ℕ, g (j + k)‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg hgj_nonneg)]

/-- Asymptotically equivalent real sequences have asymptotically equivalent shifted tails
when the comparison sequence is summable and eventually positive. -/
theorem tsum_nat_add {u v : ℕ → ℝ} (h : u ~[atTop] v) (hv : Summable v)
    (hv_pos : ∀ᶠ j in atTop, 0 < v j) :
    (fun j : ℕ ↦ ∑' k : ℕ, u (j + k)) ~[atTop]
      (fun j : ℕ ↦ ∑' k : ℕ, v (j + k)) := by
  -- Transfer the original little-o error estimate through shifted tail summation.
  have huv : Summable (u - v) := summable_of_isBigO_nat hv h.isLittleO.isBigO
  have hu : Summable u := by
    simpa only [Pi.add_apply, Pi.sub_apply, sub_add_cancel] using huv.add hv
  have hv_nonneg : ∀ᶠ j in atTop, 0 ≤ v j := hv_pos.mono fun _ hj ↦ hj.le
  have htail := natTail_isLittleO h hv hv_nonneg
  -- Linearity of `tsum` identifies the summed error with the difference of the tails.
  have tailSub :
      (fun j : ℕ ↦ ∑' k : ℕ, (u - v) (j + k)) =
        (fun j : ℕ ↦ ∑' k : ℕ, u (j + k)) - (fun j : ℕ ↦ ∑' k : ℕ, v (j + k)) := by
    funext j
    have huj : Summable (fun k : ℕ ↦ u (j + k)) := by
      simpa only [Nat.add_comm] using (summable_nat_add_iff j).2 hu
    have hvj : Summable (fun k : ℕ ↦ v (j + k)) := by
      simpa only [Nat.add_comm] using (summable_nat_add_iff j).2 hv
    simpa only [Pi.sub_apply] using huj.tsum_sub hvj
  rw [Asymptotics.IsEquivalent, ← tailSub]
  exact htail

end Asymptotics.IsEquivalent

namespace TailSum

universe u

/-- A pointwise majorant bounds the norm of every shifted vector tail when both
the majorant and the sequence of increment norms are summable. -/
theorem norm_tsum_nat_add_le_of_majorant
    {E : Type u} [NormedAddCommGroup E] {d : ℕ → E} {m : ℕ → ℝ}
    (hdNorm : Summable (fun j : ℕ ↦ ‖d j‖)) (hm : Summable m)
    (hbound : ∀ j : ℕ, ‖d j‖ ≤ m j) (n : ℕ) :
    ‖∑' k : ℕ, d (n + k)‖ ≤ ∑' k : ℕ, m (n + k) := by
  have hdn : Summable (fun k : ℕ ↦ ‖d (n + k)‖) := by
    have hshift := (summable_nat_add_iff n).mpr hdNorm
    have hcomm : ∀ k : ℕ, ‖d (k + n)‖ = ‖d (n + k)‖ := by
      intro k
      rw [Nat.add_comm k n]
    exact hshift.congr hcomm
  have hmn : Summable (fun k : ℕ ↦ m (n + k)) := by
    have hshift := (summable_nat_add_iff n).mpr hm
    have hcomm : ∀ k : ℕ, m (k + n) = m (n + k) := by
      intro k
      rw [Nat.add_comm k n]
    exact hshift.congr hcomm
  have hshiftBound : ∀ k : ℕ, ‖d (n + k)‖ ≤ m (n + k) := by
    intro k
    exact hbound (n + k)
  calc
    ‖∑' k : ℕ, d (n + k)‖ ≤ ∑' k : ℕ, ‖d (n + k)‖ :=
      norm_tsum_le_tsum_norm hdn
    _ ≤ ∑' k : ℕ, m (n + k) :=
      hdn.tsum_le_tsum hshiftBound hmn

/-- If the increment norms and the comparison sequence are summable and
`K * u j` bounds each increment norm, the shifted comparison sum scaled by
`K` bounds the norm of the shifted vector tail. -/
theorem norm_tsum_nat_add_le_of_scaled_majorant
    {E : Type u} [NormedAddCommGroup E] {d : ℕ → E} {u : ℕ → ℝ} {K : ℝ}
    (hdNorm : Summable (fun j : ℕ ↦ ‖d j‖)) (hu : Summable u)
    (hbound : ∀ j : ℕ, ‖d j‖ ≤ K * u j) (n : ℕ) :
    ‖∑' k : ℕ, d (n + k)‖ ≤ K * (∑' k : ℕ, u (n + k)) := by
  have hmajorant : Summable (fun j : ℕ ↦ K * u j) := hu.mul_left K
  have hbase := norm_tsum_nat_add_le_of_majorant hdNorm hmajorant hbound n
  have hun : Summable (fun k : ℕ ↦ u (n + k)) := by
    have hshift := (summable_nat_add_iff n).mpr hu
    have hcomm : ∀ k : ℕ, u (k + n) = u (n + k) := by
      intro k
      rw [Nat.add_comm k n]
    exact hshift.congr hcomm
  calc
    ‖∑' k : ℕ, d (n + k)‖ ≤ ∑' k : ℕ, K * u (n + k) := hbase
    _ = K * (∑' k : ℕ, u (n + k)) := by rw [hun.tsum_mul_left]

/-- If the increment norms and the `p`th powers of the comparison sequence are
summable, a pointwise bound by those powers scaled by `K` gives the corresponding
shifted vector-tail bound for any natural exponent `p`. -/
theorem norm_tsum_nat_add_le_of_power_bound
    {E : Type u} [NormedAddCommGroup E] {d : ℕ → E} {ε : ℕ → ℝ}
    {K : ℝ} (p : ℕ) (hdNorm : Summable (fun j : ℕ ↦ ‖d j‖))
    (hε : Summable (fun j : ℕ ↦ ε j ^ p))
    (hbound : ∀ j : ℕ, ‖d j‖ ≤ K * ε j ^ p) (n : ℕ) :
    ‖∑' k : ℕ, d (n + k)‖ ≤ K * (∑' k : ℕ, ε (n + k) ^ p) := by
  exact norm_tsum_nat_add_le_of_scaled_majorant hdNorm hε hbound n

end TailSum
