/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Real.Support
public import Mathlib.Analysis.Convolution
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Convolution and approximation to the identity on the real line

Real convolution is expressed as the Lebesgue integral of
`t ↦ f (x - t) * g t` and agrees with Mathlib's bilinear convolution.
For continuous compactly supported functions the convolution is continuous
and compactly supported, commutes with exchange of the factors, and
satisfies the additivity and scalar multiplication identities.

On `[0, 1]`, convolution with an interval-supported function preserves the
degree bound of a polynomial profile under the stated support conditions.
A nonnegative kernel of mass one gives a uniform approximation estimate
on the interval from a modulus of continuity and a bound on the kernel's
tail mass.

## References

* Terence Tao, *Analysis II*, Section 3.8.
-/

public section

open Filter
open scoped Pointwise Convolution

/-- A normalized continuous nonnegative kernel supported on the unit interval about zero is an approximation to the identity when its values outside the prescribed radius are small. -/
def IsApproximationToIdentity (ε δ : ℝ) (f : ℝ → ℝ) : Prop :=
  0 < ε ∧ 0 < δ ∧ δ < 1 ∧
    IsSupportedOnIcc (-1) 1 f ∧
    (∀ x : ℝ, 0 ≤ f x) ∧
    Continuous f ∧
    (∫ x, f x) = 1 ∧
    ∀ x : ℝ, δ ≤ |x| → |x| ≤ 1 → |f x| ≤ ε

/-- Convolution with an interval-supported continuous function preserves a polynomial's degree bound on the unit interval. -/
theorem MeasureTheory.exists_polynomial_convolution_on_Icc
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfs : IsSupportedOnIcc 0 1 f) (hgs : IsSupportedOnIcc (-1) 1 g)
    (p : Polynomial ℝ) (hpIcc : ∀ x ∈ Set.Icc (-1 : ℝ) 1, g x = p.eval x) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ p.natDegree ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x = q.eval x := by
  let Q (m : ℕ) (a : ℝ) : Polynomial ℝ :=
    (Finset.range (m + 1)).sum (fun k =>
      Polynomial.monomial k
        (a * ((-1 : ℝ) ^ (k + m) * (Nat.choose m k : ℝ) *
          (∫ t in (0 : ℝ)..1, f t * t ^ (m - k)))) )
  have hQdeg (m : ℕ) (a : ℝ) : (Q m a).natDegree ≤ m := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro k hk
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  have hQeval (m : ℕ) (a : ℝ) : ∀ x : ℝ,
      (∫ t in (0 : ℝ)..1, f t * (Polynomial.monomial m a).eval (x - t)) = (Q m a).eval x := by
    intro x
    have hIntegrableTerm :
        ∀ k ∈ Finset.range (m + 1),
          IntervalIntegrable
            (fun t : ℝ =>
              (a * ((-1 : ℝ) ^ (k + m) * x ^ k * (Nat.choose m k : ℝ))) *
                (f t * t ^ (m - k)))
            MeasureTheory.MeasureSpace.volume 0 1 := by
      intro k hk
      have hcont :
          Continuous
            (fun t : ℝ =>
              (a * ((-1 : ℝ) ^ (k + m) * x ^ k * (Nat.choose m k : ℝ))) *
                (f t * t ^ (m - k))) := by
        exact continuous_const.mul (hf.mul (continuous_id.pow (m - k)))
      exact hcont.intervalIntegrable 0 1
    have hExpand :
        (∫ t in (0 : ℝ)..1, f t * (a * (x - t) ^ m))
          = (Finset.range (m + 1)).sum (fun k =>
              (a * ((-1 : ℝ) ^ (k + m) * x ^ k * (Nat.choose m k : ℝ))) *
                (∫ t in (0 : ℝ)..1, f t * t ^ (m - k))) := by
      calc
        (∫ t in (0 : ℝ)..1, f t * (a * (x - t) ^ m))
            = ∫ t in (0 : ℝ)..1,
                (Finset.range (m + 1)).sum (fun k =>
                  (a * ((-1 : ℝ) ^ (k + m) * x ^ k * (Nat.choose m k : ℝ))) *
                    (f t * t ^ (m - k))) := by
              apply intervalIntegral.integral_congr_ae
              exact Filter.Eventually.of_forall (fun t _ => by
                rw [sub_pow]
                calc
                  f t * (a * ∑ m_1 ∈ Finset.range (m + 1),
                    (-1 : ℝ) ^ (m_1 + m) * x ^ m_1 * t ^ (m - m_1) * (Nat.choose m m_1 : ℝ))
                      = (f t * a) *
                          (∑ m_1 ∈ Finset.range (m + 1),
                            (-1 : ℝ) ^ (m_1 + m) * x ^ m_1 * t ^ (m - m_1) *
                              (Nat.choose m m_1 : ℝ)) := by
                          ac_rfl
                  _ = (Finset.range (m + 1)).sum (fun k =>
                        (f t * a) *
                          ((-1 : ℝ) ^ (k + m) * x ^ k * t ^ (m - k) *
                            (Nat.choose m k : ℝ))) := by
                        rw [Finset.mul_sum]
                  _ = (Finset.range (m + 1)).sum (fun k =>
                        f t *
                          (a * ((-1 : ℝ) ^ (k + m) * x ^ k * t ^ (m - k) *
                            (Nat.choose m k : ℝ)))) := by
                        refine Finset.sum_congr rfl ?_
                        intro k hk
                        ac_rfl
                  _ = (Finset.range (m + 1)).sum (fun k =>
                        (a * ((-1 : ℝ) ^ (k + m) * x ^ k * (Nat.choose m k : ℝ))) *
                          (f t * t ^ (m - k))) := by
                        refine Finset.sum_congr rfl ?_
                        intro k hk
                        ac_rfl)
        _ = (Finset.range (m + 1)).sum (fun k =>
              ∫ t in (0 : ℝ)..1,
                (a * ((-1 : ℝ) ^ (k + m) * x ^ k * (Nat.choose m k : ℝ))) *
                  (f t * t ^ (m - k))) :=
              intervalIntegral.integral_finsetSum hIntegrableTerm
        _ = (Finset.range (m + 1)).sum (fun k =>
              (a * ((-1 : ℝ) ^ (k + m) * x ^ k * (Nat.choose m k : ℝ))) *
                (∫ t in (0 : ℝ)..1, f t * t ^ (m - k))) := by
              refine Finset.sum_congr rfl ?_
              intro k hk
              simp [intervalIntegral.integral_const_mul]
    calc
      (∫ t in (0 : ℝ)..1, f t * (Polynomial.monomial m a).eval (x - t))
          = ∫ t in (0 : ℝ)..1, f t * (a * (x - t) ^ m) := by
              simp [Polynomial.eval_monomial]
      _ = (Finset.range (m + 1)).sum (fun k =>
            (a * ((-1 : ℝ) ^ (k + m) * x ^ k * (Nat.choose m k : ℝ))) *
              (∫ t in (0 : ℝ)..1, f t * t ^ (m - k))) := hExpand
      _ = (Finset.range (m + 1)).sum (fun k =>
            (a * ((-1 : ℝ) ^ (k + m) * (Nat.choose m k : ℝ) *
              (∫ t in (0 : ℝ)..1, f t * t ^ (m - k)))) * x ^ k) := by
            refine Finset.sum_congr rfl ?_
            intro k hk
            ac_rfl
      _ = (Q m a).eval x := by
            symm
            simpa [Q, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  let q : Polynomial ℝ := ∑ m ∈ Finset.range (p.natDegree + 1), Q m (p.coeff m)
  have hqdeg : q.natDegree ≤ p.natDegree := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    exact (hQdeg m _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
  have hq (x : ℝ) : (∫ t in (0 : ℝ)..1, f t * p.eval (x - t)) = q.eval x := by
    calc
      (∫ t in (0 : ℝ)..1, f t * p.eval (x - t)) =
          ∫ t in (0 : ℝ)..1, ∑ m ∈ Finset.range (p.natDegree + 1),
            f t * (Polynomial.monomial m (p.coeff m)).eval (x - t) := by
        congr 1
        funext t
        conv_lhs => rw [p.as_sum_range]
        simp only [Polynomial.eval_finsetSum, Finset.mul_sum]
      _ = ∑ m ∈ Finset.range (p.natDegree + 1),
          ∫ t in (0 : ℝ)..1, f t * (Polynomial.monomial m (p.coeff m)).eval (x - t) := by
        apply intervalIntegral.integral_finsetSum
        intro m hm
        exact (hf.mul ((Polynomial.monomial m (p.coeff m)).continuous.comp
          (continuous_const.sub continuous_id))).intervalIntegrable 0 1
      _ = ∑ m ∈ Finset.range (p.natDegree + 1), (Q m (p.coeff m)).eval x := by
        apply Finset.sum_congr rfl
        intro m hm
        exact hQeval m _ x
      _ = q.eval x := by simp [q, Polynomial.eval_finsetSum]
  have hrewrite :
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x = ∫ t in (0 : ℝ)..1, f t * p.eval (x - t) := by
    intro x hx
    have hswap :
        (∫ t, f (x - t) * g t) = ∫ t, f t * g (x - t) := by
      calc
        (∫ t, f (x - t) * g t)
            = (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x := by
              simpa using
                (MeasureTheory.convolution_mul_swap
                  (μ := (MeasureTheory.MeasureSpace.volume : MeasureTheory.Measure ℝ))
                  (f := f) (g := g) (x := x)).symm
        _ = ∫ t, f t * g (x - t) := by
              simpa [MeasureTheory.convolution_def]
    have hsupp_f : Function.support f ⊆ Set.Ioc (0 : ℝ) 1 :=
      IsSupportedOnIcc.support_subset_Ioc hf hfs
    have hsupp_integrand : Function.support (fun t : ℝ => f t * g (x - t)) ⊆ Set.Ioc (0 : ℝ) 1 :=
      Set.Subset.trans (Function.support_mul_subset_left (f := f) (g := fun t => g (x - t))) hsupp_f
    calc
      (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x = ∫ t, f (x - t) * g t := MeasureTheory.convolution_mul_swap
      _ = ∫ t, f t * g (x - t) := hswap
      _ = ∫ t in (0 : ℝ)..1, f t * g (x - t) :=
        (intervalIntegral.integral_eq_integral_of_support_subset hsupp_integrand).symm
      _ = ∫ t in (0 : ℝ)..1, f t * p.eval (x - t) := by
        apply intervalIntegral.integral_congr_ae
        exact Filter.Eventually.of_forall (fun t ht => by
          have h01 : (0 : ℝ) ≤ 1 := by norm_num
          have htIoc : t ∈ Set.Ioc (0 : ℝ) 1 := by
            simpa [Set.uIoc_of_le h01] using ht
          have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt htIoc.1, htIoc.2⟩
          have hxt : x - t ∈ Set.Icc (-1 : ℝ) 1 := by
            constructor
            · linarith [hx.1, htIcc.2]
            · linarith [hx.2, htIcc.1]
          rw [hpIcc (x - t) hxt])
  refine ⟨q, hqdeg, ?_⟩
  intro x hx
  exact (hrewrite x hx).trans (hq x)

/-- A nonnegative integrable kernel of mass one approximates a bounded continuous interval-supported function with error at most `(1 + 4 * M) * ε` under the stated modulus and tail bounds. -/
lemma convolution_approx_identity_bound
    (f g : ℝ → ℝ) (hf : Continuous f) (hfs : IsSupportedOnIcc 0 1 f)
    (M : ℝ) (hM : 0 < M) (hbound : ∀ x : ℝ, |f x| ≤ M)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1)
    (hmod : ∀ x y : ℝ, |x - y| < δ → |f x - f y| < ε)
    (hg_integrable : MeasureTheory.Integrable g)
    (hg_one : ∫ t, g t = 1)
    (hg_nonneg : ∀ t : ℝ, 0 ≤ g t)
    (hg_tail : ∫ t in {t : ℝ | |t| ≥ δ}, |g t| < ε) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |(f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x - f x| ≤ (1 + 4 * M) * ε := by
  intro x hx
  let s : Set ℝ := {t : ℝ | |t| < δ}
  let h : ℝ → ℝ := fun t => (f (x - t) - f x) * g t
  have hs_meas : MeasurableSet s := by
    simpa [s] using (isOpen_lt continuous_abs continuous_const).measurableSet
  have hε_nonneg : 0 ≤ ε := le_of_lt hε
  have h2M_nonneg : 0 ≤ 2 * M := by nlinarith [hM]
  have h_abs_diff_bound : ∀ t : ℝ, |f (x - t) - f x| ≤ 2 * M := by
    intro t
    calc
      |f (x - t) - f x| ≤ |f (x - t)| + |f x| := abs_sub _ _
      _ ≤ M + M := add_le_add (hbound (x - t)) (hbound x)
      _ = 2 * M := by ring
  have h_rewrite_error :
      (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x - f x = ∫ t, h t := by
    have h_int_shift : MeasureTheory.Integrable (fun t : ℝ => f (x - t) * g t) := by
      refine MeasureTheory.Integrable.bdd_mul (c := M) hg_integrable
        (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall (fun t => by
        simpa [Real.norm_eq_abs] using hbound (x - t))
    have h_int_const : MeasureTheory.Integrable (fun t : ℝ => f x * g t) :=
      hg_integrable.const_mul (f x)
    have hfx_eq_integral : f x = ∫ t, f x * g t := by
      calc
        f x = f x * 1 := by ring
        _ = f x * ∫ t, g t := by rw [hg_one]
        _ = ∫ t, f x * g t := by
              symm
              simpa using (MeasureTheory.integral_const_mul (f x) g)
    have h_sub_rewrite :
        (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x - f x =
          ∫ t, (f (x - t) * g t - f x * g t) := by
      calc
        (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x - f x
            = (∫ t, f (x - t) * g t) - f x := by
                rw [MeasureTheory.convolution_mul_swap]
        _ = (∫ t, f (x - t) * g t) - (∫ t, f x * g t) := by rw [← hfx_eq_integral]
        _ = ∫ t, (f (x - t) * g t - f x * g t) := by
              symm
              exact MeasureTheory.integral_sub h_int_shift h_int_const
    calc
      (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x - f x
          = ∫ t, (f (x - t) * g t - f x * g t) := h_sub_rewrite
      _ = ∫ t, h t := by
            apply MeasureTheory.integral_congr_ae
            exact Filter.Eventually.of_forall (fun t => by
              change f (x - t) * g t - f x * g t = (f (x - t) - f x) * g t
              ring)
  have h_integrable_h : MeasureTheory.Integrable h := by
    have h_int_shift : MeasureTheory.Integrable (fun t : ℝ => f (x - t) * g t) := by
      refine MeasureTheory.Integrable.bdd_mul (c := M) hg_integrable
        (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall (fun t => by
        simpa [Real.norm_eq_abs] using hbound (x - t))
    have h_int_const : MeasureTheory.Integrable (fun t : ℝ => f x * g t) :=
      hg_integrable.const_mul (f x)
    have h_int_sub : MeasureTheory.Integrable (fun t : ℝ => f (x - t) * g t - f x * g t) :=
      h_int_shift.sub h_int_const
    refine h_int_sub.congr ?_
    exact Filter.Eventually.of_forall (fun t => by
      change f (x - t) * g t - f x * g t = (f (x - t) - f x) * g t
      ring)
  have h_near_ae :
      ∀ᵐ t ∂MeasureTheory.MeasureSpace.volume.restrict s, |h t| ≤ ε * |g t| := by
    rw [MeasureTheory.ae_restrict_iff' hs_meas]
    exact Filter.Eventually.of_forall (fun t ht => by
      have hdist : |(x - t) - x| < δ := by
        simpa [abs_neg, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using! ht
      have hmod_xt : |f (x - t) - f x| < ε := hmod (x - t) x hdist
      have hgt_nonneg : 0 ≤ |g t| := abs_nonneg (g t)
      calc
        |h t| = |f (x - t) - f x| * |g t| := by simp [h, abs_mul]
        _ ≤ ε * |g t| :=
          mul_le_mul_of_nonneg_right (le_of_lt hmod_xt) hgt_nonneg)
  have h_far_ae :
      ∀ᵐ t ∂MeasureTheory.MeasureSpace.volume.restrict sᶜ, |h t| ≤ (2 * M) * |g t| := by
    rw [MeasureTheory.ae_restrict_iff' hs_meas.compl]
    exact Filter.Eventually.of_forall (fun t ht => by
      have hδ_le : δ ≤ |t| := le_of_not_gt ht
      have hgt_nonneg : 0 ≤ |g t| := abs_nonneg (g t)
      calc
        |h t| = |f (x - t) - f x| * |g t| := by simp [h, abs_mul]
        _ ≤ (2 * M) * |g t| :=
          mul_le_mul_of_nonneg_right (h_abs_diff_bound t) hgt_nonneg)
  have h_integrable_abs_h : MeasureTheory.Integrable (fun t => |h t|) := h_integrable_h.norm
  have h_integrable_abs_h_s :
      MeasureTheory.Integrable (fun t => |h t|)
        (MeasureTheory.MeasureSpace.volume.restrict s) :=
    h_integrable_abs_h.mono_measure MeasureTheory.Measure.restrict_le_self
  have h_integrable_abs_h_sc :
      MeasureTheory.Integrable (fun t => |h t|)
        (MeasureTheory.MeasureSpace.volume.restrict sᶜ) :=
    h_integrable_abs_h.mono_measure MeasureTheory.Measure.restrict_le_self
  have h_integrable_eps_abs_g_s :
      MeasureTheory.Integrable (fun t => ε * |g t|)
        (MeasureTheory.MeasureSpace.volume.restrict s) :=
    (hg_integrable.norm.const_mul ε).mono_measure MeasureTheory.Measure.restrict_le_self
  have h_integrable_2M_abs_g_sc :
      MeasureTheory.Integrable (fun t => (2 * M) * |g t|)
        (MeasureTheory.MeasureSpace.volume.restrict sᶜ) :=
    (hg_integrable.norm.const_mul (2 * M)).mono_measure MeasureTheory.Measure.restrict_le_self
  have h_near_int_le :
      ∫ t in s, |h t| ≤ ε * ∫ t in s, |g t| := by
    calc
      ∫ t in s, |h t| ≤ ∫ t in s, ε * |g t| :=
        MeasureTheory.integral_mono_ae h_integrable_abs_h_s h_integrable_eps_abs_g_s h_near_ae
      _ = ε * ∫ t in s, |g t| := by
            simpa using
              (MeasureTheory.integral_const_mul ε (fun t : ℝ => |g t|)
                (μ := MeasureTheory.MeasureSpace.volume.restrict s))
  have h_far_int_le :
      ∫ t in sᶜ, |h t| ≤ (2 * M) * ∫ t in sᶜ, |g t| := by
    calc
      ∫ t in sᶜ, |h t| ≤ ∫ t in sᶜ, (2 * M) * |g t| :=
        MeasureTheory.integral_mono_ae h_integrable_abs_h_sc h_integrable_2M_abs_g_sc h_far_ae
      _ = (2 * M) * ∫ t in sᶜ, |g t| := by
            simpa using
              (MeasureTheory.integral_const_mul (2 * M) (fun t : ℝ => |g t|)
                (μ := MeasureTheory.MeasureSpace.volume.restrict sᶜ))
  have h_split_abs :
      (∫ t, |h t| ∂MeasureTheory.MeasureSpace.volume) =
        (∫ t in s, |h t| ∂MeasureTheory.MeasureSpace.volume) +
          (∫ t in sᶜ, |h t| ∂MeasureTheory.MeasureSpace.volume) := by
    simpa using (MeasureTheory.integral_add_compl hs_meas h_integrable_abs_h).symm
  have h_abs_g_eq_one : ∫ t, |g t| = 1 := by
    calc
      ∫ t, |g t| = ∫ t, g t := by
        apply MeasureTheory.integral_congr_ae
        exact Filter.Eventually.of_forall (fun t => by
          simp [abs_of_nonneg (hg_nonneg t)])
      _ = 1 := hg_one
  have h_near_mass_le_one : ∫ t in s, |g t| ≤ 1 := by
    have h_nonneg_abs_g : 0 ≤ᵐ[MeasureTheory.MeasureSpace.volume] fun t : ℝ => |g t| :=
      Filter.Eventually.of_forall (fun t => abs_nonneg (g t))
    have h_le_total :
        ∫ t in s, |g t| ≤ ∫ t, |g t| := by
      simpa using
        (MeasureTheory.integral_mono_measure
          (μ := MeasureTheory.MeasureSpace.volume.restrict s)
          (ν := MeasureTheory.MeasureSpace.volume)
          (f := fun t : ℝ => |g t|)
          MeasureTheory.Measure.restrict_le_self h_nonneg_abs_g hg_integrable.norm)
    calc
      ∫ t in s, |g t| ≤ ∫ t, |g t| := h_le_total
      _ = 1 := h_abs_g_eq_one
  have h_sc_eq_tail : sᶜ = {t : ℝ | |t| ≥ δ} := by
    ext t
    constructor
    · intro ht
      have ht' : ¬ |t| < δ := by simpa [s] using ht
      exact le_of_not_gt ht'
    · intro ht
      have ht' : ¬ |t| < δ := not_lt_of_ge ht
      simpa [s] using ht'
  have h_far_mass_lt : ∫ t in sᶜ, |g t| < ε := by
    simpa [h_sc_eq_tail] using hg_tail
  have h_far_mass_le : ∫ t in sᶜ, |g t| ≤ ε := le_of_lt h_far_mass_lt
  have h_int_abs_le :
      ∫ t, |h t| ≤ ε * (∫ t in s, |g t|) + (2 * M) * (∫ t in sᶜ, |g t|) := by
    have h_sum_le :
        (∫ t in s, |h t| ∂MeasureTheory.MeasureSpace.volume) +
            (∫ t in sᶜ, |h t| ∂MeasureTheory.MeasureSpace.volume)
          ≤ (ε * (∫ t in s, |g t|)) + ((2 * M) * (∫ t in sᶜ, |g t|)) :=
      by exact add_le_add h_near_int_le h_far_int_le
    calc
      ∫ t, |h t| = (∫ t in s, |h t| ∂MeasureTheory.MeasureSpace.volume) +
          (∫ t in sᶜ, |h t| ∂MeasureTheory.MeasureSpace.volume) := by simpa using h_split_abs
      _ ≤ (ε * (∫ t in s, |g t|)) + ((2 * M) * (∫ t in sᶜ, |g t|)) := h_sum_le
  have h_mid_le :
      ε * (∫ t in s, |g t|) + (2 * M) * (∫ t in sᶜ, |g t|) ≤ ε * 1 + (2 * M) * ε := by
    have hsum := add_le_add
      (mul_le_mul_of_nonneg_left h_near_mass_le_one hε_nonneg)
      (mul_le_mul_of_nonneg_left h_far_mass_le h2M_nonneg)
    simpa using hsum
  have h_coeff_le : (1 + 2 * M) * ε ≤ (1 + 4 * M) * ε := by
    have h12_le_h14 : 1 + 2 * M ≤ 1 + 4 * M := by nlinarith [hM]
    exact mul_le_mul_of_nonneg_right h12_le_h14 hε_nonneg
  calc
    |(f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x - f x| = |∫ t, h t| := by rw [h_rewrite_error]
    _ ≤ ∫ t, |h t| := by
          simpa [Real.norm_eq_abs] using
            (MeasureTheory.norm_integral_le_integral_norm (f := h))
    _ ≤ ε * (∫ t in s, |g t|) + (2 * M) * (∫ t in sᶜ, |g t|) := h_int_abs_le
    _ ≤ ε * 1 + (2 * M) * ε := h_mid_le
    _ = (1 + 2 * M) * ε := by ring
    _ ≤ (1 + 4 * M) * ε := h_coeff_le

/-- The convolution of real functions `f` and `g` at `x` is the Lebesgue integral of
`t ↦ f (x - t) * g t`. -/
@[expose] noncomputable def realConvolutionFun (f g : ℝ → ℝ) : ℝ → ℝ :=
  fun x => ∫ t, f (x - t) * g t

/-- The real integral convention agrees with bilinear convolution for real multiplication. -/
lemma realConvolutionFun_eq_convolution (f g : ℝ → ℝ) :
    realConvolutionFun f g =
      MeasureTheory.convolution f g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.MeasureSpace.volume := by
  funext x
  simpa [realConvolutionFun] using (MeasureTheory.convolution_mul_swap
    (μ := (MeasureTheory.MeasureSpace.volume : MeasureTheory.Measure ℝ)) (f := f) (g := g) (x := x)).symm

/-- The convolution of two compactly supported real functions is compactly supported. -/
theorem isCompactlySupported_convolution
    (u v : ℝ → ℝ) (hu : IsCompactlySupported u) (hv : IsCompactlySupported v) :
    IsCompactlySupported (realConvolutionFun u v) := by
  rw [isCompactlySupported_iff_hasCompactSupport, realConvolutionFun_eq_convolution]
  exact HasCompactSupport.convolution (ContinuousLinearMap.mul ℝ ℝ)
    (IsCompactlySupported.hasCompactSupport u hu)
    (IsCompactlySupported.hasCompactSupport v hv)

/-- Convolution is additive in its right argument for continuous functions whose right factors have compact support. -/
lemma convolution_add_right
    (u v w : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v) (hw : Continuous w)
    (hvs : IsCompactlySupported v) (hws : IsCompactlySupported w) :
    ∀ x : ℝ,
      realConvolutionFun u (fun t => v t + w t) x =
        realConvolutionFun u v x + realConvolutionFun u w x := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hvs' : HasCompactSupport v :=
    IsCompactlySupported.hasCompactSupport v hvs
  have hws' : HasCompactSupport w :=
    IsCompactlySupported.hasCompactSupport w hws
  have hconv_v : MeasureTheory.ConvolutionExists u v L MeasureTheory.MeasureSpace.volume :=
    hvs'.convolutionExists_right (L := L) hu.locallyIntegrable hv
  have hconv_w : MeasureTheory.ConvolutionExists u w L MeasureTheory.MeasureSpace.volume :=
    hws'.convolutionExists_right (L := L) hu.locallyIntegrable hw
  have hdistrib :
      MeasureTheory.convolution u (v + w) L MeasureTheory.MeasureSpace.volume =
        MeasureTheory.convolution u v L MeasureTheory.MeasureSpace.volume +
          MeasureTheory.convolution u w L MeasureTheory.MeasureSpace.volume :=
    MeasureTheory.ConvolutionExists.distrib_add (L := L) (μ := MeasureTheory.MeasureSpace.volume) hconv_v hconv_w
  intro x
  have hdistrib_x := congrArg (fun F : ℝ → ℝ => F x) hdistrib
  have hadd_fun : (fun t : ℝ => v t + w t) = v + w := rfl
  rw [hadd_fun]
  simpa [Pi.add_apply, L, realConvolutionFun_eq_convolution] using hdistrib_x

/-- Continuous compactly supported real functions have continuous compactly supported convolution, with commutativity, right additivity, and both scalar identities. -/
theorem convolution_basic_properties
    (f g h : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hfs : IsCompactlySupported f) (hgs : IsCompactlySupported g)
    (hhs : IsCompactlySupported h) :
    (Continuous (realConvolutionFun f g) ∧ IsCompactlySupported (realConvolutionFun f g)) ∧
      (∀ x : ℝ, realConvolutionFun f g x = realConvolutionFun g f x) ∧
        (∀ x : ℝ,
          realConvolutionFun f (fun t => g t + h t) x =
            realConvolutionFun f g x + realConvolutionFun f h x) ∧
          (∀ c x : ℝ,
            realConvolutionFun f (fun t => c * g t) x =
              realConvolutionFun (fun t => c * f t) g x ∧
            realConvolutionFun f (fun t => c * g t) x =
              c * realConvolutionFun f g x) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hgs' : HasCompactSupport g :=
    IsCompactlySupported.hasCompactSupport g hgs
  have hcont_conv :
      Continuous (MeasureTheory.convolution f g L MeasureTheory.MeasureSpace.volume) :=
    hgs'.continuous_convolution_right (L := L) hf.locallyIntegrable hg
  have hcont : Continuous (realConvolutionFun f g) := by
    simpa [L, realConvolutionFun_eq_convolution] using hcont_conv
  have hcomp : IsCompactlySupported (realConvolutionFun f g) :=
    isCompactlySupported_convolution f g hfs hgs
  have hmul_flip : L.flip = L := by
    ext
    exact mul_comm _ _
  have hflip :
      MeasureTheory.convolution g f L MeasureTheory.MeasureSpace.volume =
        MeasureTheory.convolution f g L MeasureTheory.MeasureSpace.volume := by
    simpa [hmul_flip, L] using
      (MeasureTheory.convolution_flip (L := L)
        (μ := (MeasureTheory.MeasureSpace.volume : MeasureTheory.Measure ℝ)) (f := f) (g := g))
  have hcomm : ∀ x : ℝ, realConvolutionFun f g x = realConvolutionFun g f x := by
    intro x
    have hflip_x := congrArg (fun F : ℝ → ℝ => F x) hflip
    simpa [L, realConvolutionFun_eq_convolution] using hflip_x.symm
  have hadd :
      ∀ x : ℝ,
        realConvolutionFun f (fun t => g t + h t) x =
          realConvolutionFun f g x + realConvolutionFun f h x :=
    convolution_add_right f g h hf hg hh hgs hhs
  have hsmul_right :
      ∀ c x : ℝ,
        realConvolutionFun f (fun t => c * g t) x = c * realConvolutionFun f g x := by
    intro c x
    have hconv_smul :=
      MeasureTheory.convolution_smul (L := L) (μ := MeasureTheory.MeasureSpace.volume)
        (f := f) (g := g) (y := c)
    have hconv_smul_x := congrArg (fun F : ℝ → ℝ => F x) hconv_smul
    have hsmul_fun : (fun t : ℝ => c * g t) = c • g := by
      funext t
      simp [Pi.smul_apply]
    rw [hsmul_fun]
    simpa [L, Pi.smul_apply, realConvolutionFun_eq_convolution] using hconv_smul_x
  have hsmul_left :
      ∀ c x : ℝ,
        realConvolutionFun (fun t => c * f t) g x = c * realConvolutionFun f g x := by
    intro c x
    have hsmul_conv :=
      MeasureTheory.smul_convolution (L := L) (μ := MeasureTheory.MeasureSpace.volume)
        (f := f) (g := g) (y := c)
    have hsmul_conv_x := congrArg (fun F : ℝ → ℝ => F x) hsmul_conv
    have hsmul_fun : (fun t : ℝ => c * f t) = c • f := by
      funext t
      simp [Pi.smul_apply]
    rw [hsmul_fun]
    simpa [L, Pi.smul_apply, realConvolutionFun_eq_convolution] using hsmul_conv_x
  refine ⟨⟨hcont, hcomp⟩, hcomm, hadd, ?_⟩
  intro c x
  constructor
  · calc
      realConvolutionFun f (fun t => c * g t) x = c * realConvolutionFun f g x := hsmul_right c x
      _ = realConvolutionFun (fun t => c * f t) g x := (hsmul_left c x).symm
  · exact hsmul_right c x
