/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import ReasLib.Analysis.Asymptotics.Ratio
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import ReasLib.Analysis.SpecialFunctions.Logarithm

/-!
# Inversion of real-power and logarithmic-power asymptotics

For positive inputs, asymptotic equivalence can be recovered from real powers or,
at zero, from a positive power multiplied by the negative logarithm.
-/

public section

noncomputable section

open Filter Asymptotics
open scoped Topology

namespace Asymptotics

/-- If `R / (δ * α ^ (-r))` tends to a positive constant `C` along `l` and `α`
is asymptotically equivalent to a nonnegative family `β`, then `R` is asymptotically
equivalent to `C * δ * β ^ (-r)` along `l`. -/
lemma isEquivalent_mul_rpow_of_div_tendsto {ι : Type*} {l : Filter ι}
    {R α β δ : ι → ℝ} {r C : ℝ}
    (hC : 0 < C) (hβ : ∀ n, 0 ≤ β n)
    (hparam : α ~[l] β)
    (hlim : Tendsto (fun n ↦ R n / (δ n * (α n) ^ (-r))) l (𝓝 C)) :
    R ~[l] (fun n ↦ C * δ n * (β n) ^ (-r)) := by
  have h₁ := isEquivalent_const_mul_of_div_tendsto hC.ne' hlim
  have h₂ := (IsEquivalent.refl (u := fun n ↦ C * δ n) (l := l)).mul
    (hparam.rpow (r := -r) hβ)
  exact (h₁.congr_right (Eventually.of_forall fun n ↦ by dsimp; ring)).trans h₂

end Asymptotics

namespace Asymptotics.IsEquivalent

/-- An asymptotic equivalent for a nonzero real power of an eventually positive family
gives an equivalent for the family by raising the comparison to the reciprocal power.
The comparison is a positive scalar multiple of a nonnegative family. -/
lemma of_rpow_const_mul {ι : Type*} {l : Filter ι} {α δ : ι → ℝ} {a C : ℝ}
    (ha : a ≠ 0) (hC : 0 < C) (hδ : ∀ n, 0 ≤ δ n)
    (hα : ∀ᶠ n in l, 0 < α n)
    (h : (fun n ↦ (α n) ^ a) ~[l] (fun n ↦ C * δ n)) :
    α ~[l] (fun n ↦ C ^ (1 / a) * (δ n) ^ (1 / a)) := by
  have hr := h.rpow (r := 1 / a) (fun n ↦ mul_nonneg hC.le (hδ n))
  have hl : (fun n ↦ ((α n) ^ a) ^ (1 / a)) =ᶠ[l] α := by
    filter_upwards [hα] with n hn
    rw [← Real.rpow_mul hn.le, mul_one_div_cancel ha, Real.rpow_one]
  have hright : (fun n ↦ (C * δ n) ^ (1 / a)) =ᶠ[l]
      (fun n ↦ C ^ (1 / a) * (δ n) ^ (1 / a)) :=
    Eventually.of_forall fun n ↦ Real.mul_rpow hC.le (hδ n)
  exact (hr.congr_left hl).congr_right hright

end Asymptotics.IsEquivalent

namespace Real

/-- The logarithmic power profile with exponent `a` is `x ^ a` times the negative
logarithm of `x`. -/
@[expose] def logPower (a x : ℝ) : ℝ := x ^ a * (-Real.log x)

/-- Evaluating the logarithmic power profile gives the power times the negative logarithm. -/
theorem logPower_apply (a x : ℝ) : logPower a x = x ^ a * (-Real.log x) := rfl

/-- On positive inputs, the logarithmic power profile of a product splits into
the scaled profile of the second factor and the logarithm of the first factor. -/
theorem logPower_mul {a t β : ℝ} (ht : 0 < t) (hβ : 0 < β) :
    logPower a (t * β) =
      t ^ a * logPower a β - t ^ a * β ^ a * Real.log t := by
  simp only [logPower_apply, Real.mul_rpow ht.le hβ.le, Real.log_mul ht.ne' hβ.ne']
  ring

/-- For a positive exponent, the logarithmic power profile tends to zero along an
eventually positive family tending to zero. -/
lemma logPower_tendsto_zero {ι : Type*} {l : Filter ι} {α : ι → ℝ} {a : ℝ} (ha : 0 < a)
    (hα : Tendsto α l (𝓝 0)) (hαpos : ∀ᶠ n in l, 0 < α n) :
    Tendsto (fun n ↦ logPower a (α n)) l (𝓝 0) := by
  have ht := (tendsto_log_mul_rpow_nhdsGT_zero ha).comp
    (tendsto_nhdsWithin_iff.2 ⟨hα, hαpos⟩)
  simpa [logPower, mul_comm] using! ht.neg

/-- Along an eventually positive family tending to zero, the logarithm of the reciprocal
of the logarithmic power profile with positive exponent `a` is asymptotically equivalent
to `a` times the negative logarithm of the family. -/
lemma log_inv_logPower_equivalent {ι : Type*} {l : Filter ι} {α : ι → ℝ} {a : ℝ} (ha : 0 < a)
    (hα : Tendsto α l (𝓝 0)) (hαpos : ∀ᶠ n in l, 0 < α n) :
    (fun n ↦ Real.log ((logPower a (α n))⁻¹)) ~[l]
      (fun n ↦ a * (-Real.log (α n))) := by
  have hu := Real.tendsto_neg_log_of_pos hα hαpos
  have hl : Tendsto (fun n ↦ Real.log (-Real.log (α n)) / (-Real.log (α n))) l (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hu
  apply Asymptotics.isEquivalent_const_mul_of_div_tendsto ha.ne'
  have ht := (tendsto_const_nhds (x := a) (f := l)).sub hl
  simp only [sub_zero] at ht
  apply ht.congr'
  filter_upwards [hαpos, hu.eventually (eventually_gt_atTop 0)] with n hn hun
  rw [Real.log_inv, logPower, Real.log_mul (Real.rpow_pos_of_pos hn a).ne' hun.ne',
    Real.log_rpow hn]
  field_simp [ne_of_lt (neg_pos.1 hun)]
  ring

end Real

namespace Asymptotics.IsEquivalent

/-- For two eventually positive families tending to zero, asymptotic equivalence of
their logarithmic power profiles with the same positive exponent implies asymptotic
equivalence of the families. -/
lemma of_logPower {ι : Type*} {l : Filter ι} {α β : ι → ℝ} {a : ℝ} (ha : 0 < a)
    (hα : Tendsto α l (𝓝 0)) (hαpos : ∀ᶠ n in l, 0 < α n)
    (hβ : Tendsto β l (𝓝 0)) (hβpos : ∀ᶠ n in l, 0 < β n)
    (heq : (fun n ↦ Real.logPower a (α n)) ~[l] (fun n ↦ Real.logPower a (β n))) :
    α ~[l] β := by
  have hu := Real.tendsto_neg_log_of_pos hα hαpos
  have hv := Real.tendsto_neg_log_of_pos hβ hβpos
  have hfβ : Tendsto (fun n ↦ (Real.logPower a (β n))⁻¹) l atTop := by
    apply tendsto_inv_nhdsGT_zero.comp
    apply tendsto_nhdsWithin_iff.2
    refine ⟨Real.logPower_tendsto_zero ha hβ hβpos, ?_⟩
    filter_upwards [hβpos, hv.eventually (eventually_gt_atTop 0)] with n hn hvn
    exact mul_pos (Real.rpow_pos_of_pos hn _) hvn
  have hlogs := heq.inv.log hfβ
  have hauv := (Real.log_inv_logPower_equivalent ha hα hαpos).symm.trans
    (hlogs.trans (Real.log_inv_logPower_equivalent ha hβ hβpos))
  have hlogratio : Tendsto (fun n ↦ (-Real.log (β n)) / (-Real.log (α n))) l (𝓝 1) := by
    have hnz : ∀ᶠ n in l, a * (-Real.log (α n)) ≠ 0 :=
      (hu.eventually (eventually_gt_atTop 0)).mono fun n hn ↦ (mul_pos ha hn).ne'
    have ht := (isEquivalent_iff_tendsto_one hnz).1 hauv.symm
    change Tendsto (fun n ↦ (a * (-Real.log (β n))) / (a * (-Real.log (α n))))
      l (𝓝 1) at ht
    simpa only [mul_div_mul_left _ _ ha.ne'] using ht
  have hfratio := (isEquivalent_iff_tendsto_one
    (show ∀ᶠ n in l, Real.logPower a (β n) ≠ 0 from by
      filter_upwards [hβpos, hv.eventually (eventually_gt_atTop 0)] with n hn hvn
      exact (mul_pos (Real.rpow_pos_of_pos hn _) hvn).ne')).1 heq
  have hpow : (fun n ↦ α n ^ a) ~[l] (fun n ↦ β n ^ a) := by
    apply isEquivalent_of_tendsto_one
    have ht := hfratio.mul hlogratio
    simp only [mul_one] at ht
    apply ht.congr'
    filter_upwards [hu.eventually (eventually_gt_atTop 0),
      hv.eventually (eventually_gt_atTop 0)] with n hun hvn
    dsimp [Real.logPower]
    field_simp [ne_of_lt (neg_pos.1 hun), ne_of_lt (neg_pos.1 hvn)]
  have hratio := (isEquivalent_iff_tendsto_one
    (hβpos.mono fun n hn ↦ (Real.rpow_pos_of_pos hn a).ne')).1 hpow
  have ht := hratio.rpow_const (p := 1 / a) (Or.inl one_ne_zero)
  simp only [Real.one_rpow] at ht
  apply isEquivalent_of_tendsto_one
  apply ht.congr'
  filter_upwards [hαpos, hβpos] with n hn hmn
  change (α n ^ a / β n ^ a) ^ (1 / a) = α n / β n
  rw [← Real.div_rpow hn.le hmn.le, ← Real.rpow_mul (div_pos hn hmn).le,
    mul_one_div_cancel ha.ne', Real.rpow_one]

end Asymptotics.IsEquivalent
