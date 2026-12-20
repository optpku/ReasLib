/-
Source: https://github.com/openai/math
-/

/- Adapted from the periodic and tail-space jet evolutions in openai/math,
revision adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
module

public import ReasLib.Analysis.Calculus.Deriv.AffineExtension
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Time regularity of a graded drift-diffusion equation -/

@[expose] public noncomputable section

open Set

namespace ReasLib

/-- Continuity on every finite time interval implies continuity on the nonnegative half-line. -/
theorem continuousOn_Ici_of_continuousOn_Icc {E : Type*} [TopologicalSpace E] {u : ℝ → E}
    (hu : ∀ T ≥ 0, ContinuousOn u (Icc 0 T)) : ContinuousOn u (Ici 0) := by
  intro t ht
  have hlt : t < t + 1 := lt_add_one t
  have hc := hu (t + 1) (ht.trans hlt.le) t ⟨ht, hlt.le⟩
  apply (continuousWithinAt_inter (Iio_mem_nhds hlt)).mp
  exact hc.mono fun _ hr => ⟨hr.1, hr.2.le⟩

/-- A curve and its prescribed derivative vanish up to time zero. A right derivative
on the nonnegative half-line therefore gives the derivative on the entire real line. -/
theorem hasDerivAt_of_zero_on_nonpos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u d : ℝ → E} (hu : ∀ t ≤ 0, u t = 0) (hd : ∀ t ≤ 0, d t = 0)
    (h : ∀ t ≥ 0, HasDerivWithinAt u (d t) (Ici 0) t) (t : ℝ) : HasDerivAt u (d t) t :=
  hasDerivAt_affineExtension (g := u) (x := 0) (v := 0)
    (fun r hr => by simpa using hu r hr) (fun _ _ => rfl) hd
    (by simpa only [hd 0 le_rfl] using h 0 le_rfl)
    (fun r hr => (h r hr.le).hasDerivAt (Ici_mem_nhds hr)) t

/-- Every level of a continuous jet hierarchy is smooth in time if its derivative
is the sum of a linear diffusion term, smooth forcing and a finite bilinear drift.
The induction is simultaneous in the jet level, so the loss of two levels in the
diffusion term does not cost time regularity. -/
theorem contDiff_jet_evolution {ι : Type*} [Fintype ι] {E : ℕ → Type*}
    [∀ a, NormedAddCommGroup (E a)] [∀ a, NormedSpace ℝ (E a)]
    (ν : ℝ) (L : ∀ a, E (a+2) →L[ℝ] E a)
    (D : ∀ a, ι → E (a+1) →L[ℝ] E a)
    (B : ∀ a, E a →L[ℝ] E a →L[ℝ] E a)
    (w : ι → ∀ a, ℝ → E a) (f u : ∀ a, ℝ → E a)
    (hw : ∀ i (k a : ℕ), ContDiff ℝ k (w i a)) (hf : ∀ (k a : ℕ), ContDiff ℝ k (f a))
    (hu : ∀ a, Continuous (u a))
    (hd : ∀ a t, HasDerivAt (u a) (ν • L a (u (a+2) t) +
      (f a t - ∑ i, D a i (B (a+1) (w i (a+1) t) (u (a+1) t)))) t)
    (k a : ℕ) : ContDiff ℝ k (u a) := by
  induction k generalizing a with
  | zero => exact contDiff_zero.mpr (hu a)
  | succ k ih =>
    have hB (i : ι) := ((B (a+1)).contDiff.comp (hw i k (a+1))).clm_apply (ih (a+1))
    have hD (i : ι) := (D a i).contDiff.comp (hB i)
    have hgen := (((L a).contDiff.comp (ih (a+2))).const_smul ν).add
      ((hf k a).sub (ContDiff.sum (s := Finset.univ) (fun i _ => hD i)))
    apply contDiff_succ_iff_hasFDerivAt.mpr
    exact ⟨_, (ContinuousLinearMap.smulRightL ℝ ℝ (E a) 1).contDiff.comp hgen,
      fun t => (hd a t).hasFDerivAt⟩

/-- A weighted sum of vectors of norm at most `C` is bounded by the sum of the
norms of the weights times `C`. -/
theorem norm_sum_smul_le_sum_norm_mul {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (w : ι → ℝ) (v : ι → E) {C : ℝ}
    (hv : ∀ i, ‖v i‖ ≤ C) : ‖∑ i, w i • v i‖ ≤ (∑ i, ‖w i‖) * C := by
  calc
    _ ≤ ∑ i, ‖w i • v i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖w i‖ * C := Finset.sum_le_sum fun i _ =>
      (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _))
    _ = _ := (Finset.sum_mul ..).symm

/-- A coordinate derivative with coefficients bounded by B has norm at most n B. -/
theorem norm_sum_smul_projections_le {n : ℕ} (c : Fin n → ℝ) {B : ℝ}
    (hc : ∀ i, ‖c i‖ ≤ B) :
    ‖∑ i, c i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)‖ ≤ n * B :=
  by
    have hp (i : Fin n) : ‖(ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v
      simpa using norm_le_pi_norm v i
    calc
      _ ≤ (∑ i, ‖c i‖) * 1 := norm_sum_smul_le_sum_norm_mul c _ hp
      _ ≤ ∑ _i : Fin n, B := by simpa only [mul_one] using Finset.sum_le_sum (fun i _ => hc i)
      _ = n * B := by simp

/-- A uniform bound on the differences of jet evaluations gives uniform convergence in space. -/
theorem tendstoUniformly_of_norm_sub_bound {E H X ι : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup H] {l : Filter ι} {F : ι → E} {f : E}
    (A : E → X → H) (n : ℕ) (hsub : ∀ u v x, A (u - v) x = A u x - A v x)
    (hbound : ∀ u x, ‖A u x‖ ≤ n * ‖u‖) (hF : Filter.Tendsto F l (nhds f)) :
    TendstoUniformly (fun j x => A (F j) x) (A f) l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hn : (0 : ℝ) < n + 1 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp hF _ (div_pos hε hn)] with j hj x
  rw [dist_comm, dist_eq_norm, ← hsub]
  calc
    ‖A (F j - f) x‖ ≤ n * ‖F j - f‖ := hbound _ _
    _ ≤ ((n : ℝ) + 1) * ‖F j - f‖ := by gcongr <;> linarith
    _ < ((n : ℝ) + 1) * (ε / (n + 1)) :=
      mul_lt_mul_of_pos_left (by simpa only [dist_eq_norm] using hj) hn
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hn)

/-- A pointwise continuous family of real continuous linear maps with one
uniform norm bound is jointly continuous in the parameter and the input. -/
theorem continuous_linearFamily_of_bound {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : X → E →L[ℝ] F) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x v, ‖A x v‖ ≤ C * ‖v‖) (hc : ∀ v, Continuous (fun x => A x v)) :
    Continuous (fun p : X × E => A p.1 p.2) := by
  apply continuous_prod_of_continuous_lipschitzWith' _ ⟨C, hC⟩ _ hc
  intro x
  have h := AddMonoidHomClass.lipschitz_of_bound (A x) C (hb x)
  rwa [Real.toNNReal_of_nonneg hC] at h

/-- A scalar weight can be absorbed into the coefficients of a finite linear
combination before applying a linear map. -/
theorem smul_map_sum_smul {ι E F : Type*} [Fintype ι]
    [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (c : ℝ) (w : ι → ℝ) (v : ι → E) :
    c • L (∑ i, w i • v i) = ∑ i, (w i * c) • L (v i) := by
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, mul_comm]

/-- Agreement under restriction to a shorter interval implies agreement at
each time in the intersection of two finite intervals. -/
theorem value_eq_of_agree_on_shorter_interval {E : Type*}
    (F : (T : ℝ) → 0 ≤ T → Icc 0 T → E)
    (h : ∀ {S T} (hS : 0 ≤ S) (hT : 0 ≤ T), S ≤ T →
      ∀ (t : ℝ) (htS : t ∈ Icc 0 S) (htT : t ∈ Icc 0 T),
        F S hS ⟨t, htS⟩ = F T hT ⟨t, htT⟩)
    {S T t : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (htS : t ∈ Icc 0 S) (htT : t ∈ Icc 0 T) :
    F S hS ⟨t, htS⟩ = F T hT ⟨t, htT⟩ :=
  (le_total S T).elim (fun hST => h hS hT hST t htS htT)
    (fun hTS => (h hT hS hTS t htT htS).symm)

end ReasLib
