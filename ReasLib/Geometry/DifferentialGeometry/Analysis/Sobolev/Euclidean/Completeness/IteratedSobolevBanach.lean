/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Closedness

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Direct completeness in the finite family of weak-derivative coordinates.
Every derivative has an Lᵖ limit along the original sequence, and the closed
graph theorem identifies those limits simultaneously. -/
theorem MemWkp.exists_limit_of_cauchy {Ω : Set E} (hΩ : IsOpen Ω)
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : ℕ → E → ℝ} (hu : ∀ n, MemWkp k p (u n) Ω)
    (hc : Tendsto (fun n : ℕ × ℕ => iteratedWeakSobolevNorm k p (u n.1 - u n.2) Ω)
      atTop (𝓝 0)) :
    ∃ v, MemWkp k p v Ω ∧
      Tendsto (fun n => iteratedWeakSobolevNorm k p (u n - v) Ω) atTop (𝓝 0) := by
  classical
  let : Fact (1 ≤ p) := ⟨hp⟩
  have hex (j : ℕ) (β : Fin j → Fin d) (hj : j ≤ k) :
      ∃ v, TendstoInLp p (volume.restrict Ω) (fun n => iterWeakPartial p j β (u n) Ω) v := by
    refine exists_tendstoInLp_of_cauchy_eLpNorm
      (fun n => iterWeakPartial_memLp_of_memLp (hu n).memLp β) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
      (fun _ => zero_le) fun n => ?_
    refine le_trans (le_of_eq (eLpNorm_congr_ae (iterWeakPartial_sub_ae hp hΩ β
      ((hu n.1).le_of_le hj) ((hu n.2).le_of_le hj)).symm)) ?_
    exact eLpNorm_iterWeakPartial_le_wkpNorm p _ Ω j hj β
  choose! V hV using hex
  obtain ⟨hm, hd⟩ := MemWkp_of_iter_tendsto_eLpNorm hp hΩ k hu V
    (fun j β hj => (hV j β hj).memLp) (fun j β hj => (hV j β hj).tendsto_eLpNorm)
  refine ⟨_, hm, ?_⟩
  have ht (j : ℕ) (hj : j ∈ Finset.range (k + 1)) (β : Fin j → Fin d) :
      Tendsto (fun n => eLpNorm (iterWeakPartial p j β (u n - V 0 ![]) Ω)
        p (volume.restrict Ω)) atTop (𝓝 0) := by
    have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    refine (hV j β hle).tendsto_eLpNorm.congr' (Eventually.of_forall fun n => ?_)
    refine eLpNorm_congr_ae (Filter.EventuallyEq.symm ?_)
    refine (iterWeakPartial_sub_ae hp hΩ β ((hu n).le_of_le hle) (hm.le_of_le hle)).trans ?_
    filter_upwards [hd j β hle] with x hx
    exact congrArg (_ - ·) hx
  have hlim := tendsto_finsetSum (Finset.range (k + 1)) (fun j hj =>
    tendsto_finsetSum Finset.univ (fun β _ => ht j hj β))
  simpa only [wkpNorm_eq_sum, Finset.sum_const_zero] using hlim

/-- Identify the Sobolev limit from convergence in an auxiliary measure.
This allows chart approximations to converge in a weighted L² space even
when their weak derivatives are controlled for Lebesgue measure. -/
theorem MemWkp.limit_of_cauchy_of_tendstoInMeasure {Ω : Set E} (hΩ : IsOpen Ω)
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : ℕ → E → ℝ} (hu : ∀ n, MemWkp k p (u n) Ω)
    (hc : Tendsto (fun n : ℕ × ℕ => iteratedWeakSobolevNorm k p (u n.1 - u n.2) Ω)
      atTop (𝓝 0)) {μ : Measure E} {v : E → ℝ}
    (hv : TendstoInMeasure μ u atTop v) (hμ : ae (volume.restrict Ω) ≤ ae μ) :
    MemWkp k p v Ω ∧ Tendsto (fun n => iteratedWeakSobolevNorm k p (u n - v) Ω)
      atTop (𝓝 0) := by
  obtain ⟨w, hw, h⟩ := exists_limit_of_cauchy hΩ hp hu hc
  have hlim : TendstoInMeasure (volume.restrict Ω) u atTop w := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans_le hp).ne'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) fun n => ?_
    exact eLpNorm_iterWeakPartial_le_wkpNorm p _ Ω 0 (Nat.zero_le _) ![]
  have he := hlim.ae_eq_of_ae_le hv hμ
  refine ⟨(MemWkp_congr_ae hp hΩ he).mp hw, h.congr' (Eventually.of_forall fun n => ?_)⟩
  exact wkpNorm_congr_ae hp hΩ ((EventuallyEq.refl _ (u n)).sub he)

theorem MemWkp.exists_limit_of_wkpNorm_cauchy
    {Ω : Set E} (hΩ_open : IsOpen Ω)
    (k : ℕ) (p : ℝ≥0∞) (hp_one : 1 ≤ p)
    {u : ℕ → E → ℝ}
    (hu_mem : ∀ n, MemWkp (d := d) k p (u n) Ω)
    (hu_cauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      iteratedWeakSobolevNorm (d := d) k p (fun x => u m x - u n x) Ω ≤ ENNReal.ofReal ε) :
    ∃ u_lim : E → ℝ,
      MemWkp (d := d) k p u_lim Ω ∧
      Filter.Tendsto
        (fun n => iteratedWeakSobolevNorm (d := d) k p (fun x => u n x - u_lim x) Ω)
        Filter.atTop (𝓝 0) := by
  refine exists_limit_of_cauchy hΩ_open hp_one hu_mem ?_
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  by_cases ht : ε = ⊤
  · exact ⟨(0, 0), fun _ _ => ht.symm ▸ le_top⟩
  obtain ⟨N, hN⟩ := hu_cauchy ε.toReal (ENNReal.toReal_pos hε.ne' ht)
  exact ⟨(N, N), fun n hn => (hN n.1 n.2 hn.1 hn.2).trans ENNReal.ofReal_toReal_le⟩

end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry
