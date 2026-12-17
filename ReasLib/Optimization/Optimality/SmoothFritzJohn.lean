/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Optimality.ConstraintPenalty
public import ReasLib.Optimization.Optimality.VanishingPenalty
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Fritz John multipliers for mixed smooth constraints

A quadratic penalty yields a sequence of multiplier tuples. Normalising before taking
the limit includes abnormal multipliers and needs no constraint qualification.
Reference: Sun and Yuan, Optimization Theory and Methods, Theorem 8.2.16.
-/

public section

noncomputable section

open Filter Metric Set Topology

namespace SmoothFritzJohn

theorem exists_rescaling_subseq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (v : ℕ → F) (hv : ∀ n, v n ≠ 0) :
    ∃ (b : F) (r : ℕ → ℝ) (φ : ℕ → ℕ), ‖b‖ = 1 ∧ (∀ n, 0 < r n) ∧
      StrictMono φ ∧ Tendsto (fun n => r n • v (φ n)) atTop (𝓝 b) := by
  let w (n : ℕ) := ‖v n‖⁻¹ • v n
  have hw (n : ℕ) : w n ∈ sphere (0 : F) 1 := by
    rw [mem_sphere_zero_iff_norm]
    simp only [w, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv n))]
  obtain ⟨b, hb, φ, hφ, hlim⟩ := (isCompact_sphere _ _).tendsto_subseq hw
  exact ⟨b, fun n => ‖v (φ n)‖⁻¹, φ, mem_sphere_zero_iff_norm.mp hb,
    fun n => inv_pos.mpr (norm_pos_iff.mpr (hv _)), hφ, hlim⟩

section General

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Set ι} {c : ι → E → ℝ} {a : E}

/-- Normalise the stationary penalty multipliers on a convergent subsequence. -/
theorem exists_multipliers_of_penalty {g : E → ℝ}
    (hg : ContDiffAt ℝ 1 g a) (hc : ∀ i, ContDiffAt ℝ 1 (c i) a)
    (ha : ∀ i ∈ I, 0 ≤ c i a) {x : ℕ → E} {t : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 a)) (ht : ∀ k, 0 < t k)
    (hs : ∀ᶠ k in atTop, t k • fderiv ℝ g (x k) =
      ∑ i, (-(2 * residual I i (c i (x k)))) • fderiv ℝ (c i) (x k)) :
    ∃ (s : ℝ) (u : ι → ℝ), ‖(s, u)‖ = 1 ∧ 0 ≤ s ∧
      (∀ i ∈ I, 0 ≤ u i) ∧ (∀ i ∈ I, u i * c i a = 0) ∧
      s • fderiv ℝ g a = ∑ i, u i • fderiv ℝ (c i) a := by
  let v (k : ℕ) := (t k, fun i => -(2 * residual I i (c i (x k))))
  obtain ⟨⟨s, u⟩, r, φ, hnorm, hr, hφ, hlim⟩ := exists_rescaling_subseq v
    (fun k hk => (ht k).ne' (congrArg Prod.fst hk))
  have hxt := hx.comp hφ.tendsto_atTop
  have hs' : Tendsto (fun k => r k * t (φ k)) atTop (𝓝 s) := continuous_fst.continuousAt.tendsto.comp hlim
  have hu (i : ι) : Tendsto
      (fun k => r k * (-(2 * residual I i (c i (x (φ k)))))) atTop (𝓝 (u i)) :=
    (continuous_snd.continuousAt.tendsto.comp hlim).apply_nhds i
  refine ⟨s, u, hnorm, ge_of_tendsto hs'
    (.of_forall fun k => (mul_pos (hr k) (ht _)).le), ?_, ?_, ?_⟩
  · intro i hi
    apply ge_of_tendsto (hu i)
    filter_upwards with k
    apply mul_nonneg (hr k).le
    rw [neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (by simp [residual, hi])
  · intro i hi
    rcases (ha i hi).eq_or_lt with he | hpos
    · rw [← he, mul_zero]
    have hz : u i = 0 := by
      apply tendsto_nhds_unique_of_eventuallyEq (hu i) tendsto_const_nhds
      filter_upwards [((hc i).continuousAt.tendsto.comp hxt).eventually
        (lt_mem_nhds hpos)] with k hk
      have hle : 0 ≤ c i (x (φ k)) := le_of_lt hk
      simp [residual, hi, min_eq_right hle]
    rw [hz, zero_mul]
  · have hleft := hs'.smul ((hg.continuousAt_fderiv (by decide)).tendsto.comp hxt)
    have hright := tendsto_finsetSum Finset.univ (fun i _ =>
      (hu i).smul (((hc i).continuousAt_fderiv (by decide)).tendsto.comp hxt))
    apply tendsto_nhds_unique_of_eventuallyEq hleft hright
    filter_upwards [hφ.tendsto_atTop.eventually hs] with k hk
    simpa only [Finset.smul_sum, smul_smul, Function.comp_apply] using
      congrArg (r k • ·) hk

end General

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {a : E} {f : E → ℝ}

/-- Smooth Fritz John theorem for finitely many constraints in finite dimension.
An index in I denotes an inequality cᵢ ≥ 0, any other index denotes an equality.
The multipliers are normalised in the product norm. -/
theorem exists_multipliers (I : Set ι) (c : ι → E → ℝ)
    (hf : ContDiffAt ℝ 1 f a) (hc : ∀ i, ContDiffAt ℝ 1 (c i) a)
    (ha : ∀ i, (i ∈ I → 0 ≤ c i a) ∧ (i ∉ I → c i a = 0))
    (hm : IsLocalMinOn f {x | ∀ i, (i ∈ I → 0 ≤ c i x) ∧ (i ∉ I → c i x = 0)} a) :
    ∃ (s : ℝ) (u : ι → ℝ), ‖(s, u)‖ = 1 ∧ 0 ≤ s ∧
      (∀ i ∈ I, 0 ≤ u i) ∧ (∀ i ∈ I, u i * c i a = 0) ∧
      s • gradient f a = ∑ i, u i • gradient (c i) a := by
  have hc' : ∀ᶠ y in 𝓝 a, ∀ i, DifferentiableAt ℝ (c i) y :=
    eventually_all.mpr fun i => ((hc i).eventually (by decide)).mono
      fun _ h => h.differentiableAt (by norm_num)
  have hp : ∀ᶠ y in 𝓝 a, ContinuousAt (penalty I c) y :=
    hc'.mono fun _ h => (hasFDerivAt_penalty I c h).continuousAt
  have hm' : IsLocalMinOn f {x | penalty I c x = 0} a := by
    simp only [penalty_eq_zero_iff]
    exact hm
  obtain ⟨x, t, hx, _, ht, hmin⟩ := VanishingPenalty.exists_localMin_seq
    ((hf.eventually (by decide)).mono fun _ h => h.continuousAt) hp
      (penalty_nonneg I c) ((penalty_eq_zero_iff I c a).mpr ha) hm'
  let g (y : E) := f y + ‖y - a‖ ^ 2
  have hg : ContDiffAt ℝ 1 g a :=
    hf.add ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ)
  have hder : fderiv ℝ g a = fderiv ℝ f a := by
    have hd := ((hf.differentiableAt (by norm_num)).hasFDerivAt.add
      (((hasFDerivAt_id (𝕜 := ℝ) a).sub_const a).norm_sq)).fderiv
    simpa [g] using! hd
  obtain ⟨s, u, hn, hs, hu, hcomp, he⟩ :=
    exists_multipliers_of_penalty hg hc (I := I) (fun i => (ha i).1) hx ht (by
      filter_upwards [hmin, hx.eventually hc', hx.eventually (hg.eventually (by decide))]
        with k hmk hck hgk
      exact penalty_stationarity I c (hgk.differentiableAt (by norm_num)) hck hmk)
  refine ⟨s, u, hn, hs, hu, hcomp, ?_⟩
  rw [hder] at he
  simpa only [map_sum, map_smul, gradient] using
    congrArg (InnerProductSpace.toDual ℝ E).symm he

end SmoothFritzJohn

end
