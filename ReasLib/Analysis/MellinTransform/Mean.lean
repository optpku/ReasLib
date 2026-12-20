/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.MellinTransform.Tail

/-!
# Abelian limits of real Mellin averages

A locally integrable function with a finite limit at infinity has the
same limit under averaging against `s * x ^ (-s-1)` on `(1, ∞)` as
`s` decreases to zero. The integrability assumption allows a singularity
at 1. The tail estimate comes from the complex Mellin transform.

-/

@[expose] public section

open Real MeasureTheory Filter Set
open scoped Topology

namespace mellinTail

/-- A bound valid for all positive real abscissae. -/
theorem norm_real_le {f : ℝ → ℝ} {M T s : ℝ} (hT : 0 < T)
    (h : ∀ x > T, |f x| ≤ M) (hs : 0 < s) :
    |∫ x in Ioi T, f x * x ^ (-s - 1)| ≤ M * (T ^ (-s) / s) := by
  have eq : mellinTail T (fun x ↦ f x) s =
      ((∫ x in Ioi T, f x * x ^ (-s - 1) : ℝ) : ℂ) := by
    rw [mellinTail, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (hT.trans ht).le]
    push_cast
    rfl
  have hi := norm_le (f := fun x ↦ f x) (s := s) hT (M := M)
    (fun x hx ↦ by simpa using h x hx) hs
  simpa [eq] using hi

/-- The normalized Mellin mean at zero of a function tending to zero. -/
theorem tendsto_mul_integral_zero {f : ℝ → ℝ} (h : Tendsto f atTop (𝓝 0))
    (hi : ∀ s : ℝ, 0 < s → IntegrableOn (fun x ↦ f x * x ^ (-s - 1)) (Ioi 1)) :
    Tendsto (fun s : ℝ ↦ s * ∫ x in Ioi 1, f x * x ^ (-s - 1))
      (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨T, hf⟩ := eventually_atTop.1 ((eventually_ge_atTop (1 : ℝ)).and
    (Metric.tendsto_nhds.mp h _ (half_pos hε)))
  have hT : 1 ≤ T := (hf T le_rfl).1
  have hbound : ∀ x > T, |f x| ≤ ε / 2 :=
    fun x hx ↦ by simpa only [dist_zero_right, norm_eq_abs] using (hf x hx.le).2.le
  let g (x : ℝ) := T * |f x * x ^ (-(1 : ℝ) - 1)|
  have hg : IntegrableOn g (Ioc 1 T) :=
    ((hi 1 zero_lt_one).mono_set Ioc_subset_Ioi_self).abs.const_mul _
  have hlim : Tendsto (fun s : ℝ ↦ s * ∫ x in Ioc 1 T, g x) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (∫ x in Ioc 1 T, g x))
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds (half_pos hε))] with s hs hn
  change 0 < s at hs
  have hfront : |∫ x in Ioc 1 T, f x * x ^ (-s - 1)| ≤ ∫ x in Ioc 1 T, g x := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hg ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx.1
    have hx' : x ^ (-s - 1) ≤ x * x ^ (-(1 : ℝ) - 1) := by
      rw [mul_comm x, ← Real.rpow_add_one hx0.ne']
      exact Real.rpow_le_rpow_of_exponent_le hx.1.le (by linarith)
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _),
      abs_of_pos (Real.rpow_pos_of_pos hx0 _), mul_left_comm T]
    exact mul_le_mul_of_nonneg_left (hx'.trans
      (mul_le_mul_of_nonneg_right hx.2 (by positivity))) (abs_nonneg _)
  have htail : s * |∫ x in Ioi T, f x * x ^ (-s - 1)| ≤ ε / 2 := by
    have hu := norm_real_le (zero_lt_one.trans_le hT) hbound hs
    have ht : T ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT (by linarith)
    calc
      _ ≤ s * (ε / 2 * (1 / s)) := by grw [hu, ht]
      _ = _ := by field
  rw [dist_zero_right, Real.norm_eq_abs, ← Ioc_union_Ioi_eq_Ioi hT,
    setIntegral_union (disjoint_left.mpr fun x hx hy ↦ hx.2.not_gt hy)
      measurableSet_Ioi ((hi s hs).mono_set Ioc_subset_Ioi_self)
      ((hi s hs).mono_set (Ioi_subset_Ioi hT)), abs_mul, abs_of_pos hs]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_add_le ..) hs.le) ?_
  rw [mul_add]
  exact (add_lt_add_of_lt_of_le ((mul_le_mul_of_nonneg_left hfront hs.le).trans_lt hn)
    htail).trans_eq (add_halves ε)

/-- A finite limit is preserved by normalized Mellin averaging. -/
theorem tendsto_mul_integral {f : ℝ → ℝ} {l : ℝ} (h : Tendsto f atTop (𝓝 l))
    (hi : ∀ s : ℝ, 0 < s → IntegrableOn (fun x ↦ f x * x ^ (-s - 1)) (Ioi 1)) :
    Tendsto (fun s : ℝ ↦ s * ∫ x in Ioi 1, f x * x ^ (-s - 1))
      (𝓝[>] 0) (𝓝 l) := by
  have hc (s : ℝ) (hs : 0 < s) : IntegrableOn (fun x : ℝ ↦ l * x ^ (-s - 1)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -s - 1 < -1) zero_lt_one).const_mul l
  have hz : Tendsto (fun x ↦ f x - l) atTop (𝓝 0) := tendsto_sub_nhds_zero_iff.mpr h
  apply tendsto_sub_nhds_zero_iff.mp
  refine (tendsto_mul_integral_zero hz (fun s hs ↦ ?_)).congr' ?_
  · simp_rw [sub_mul]
    exact (hi s hs).sub (hc s hs)
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  simp_rw [sub_mul]
  rw [integral_sub (hi s hs) (hc s hs), integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith : -s - 1 < -1) zero_lt_one,
    Real.one_rpow, sub_add_cancel]
  field

end mellinTail
