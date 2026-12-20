/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Legendre
public import Mathlib.Logic.Relator
import ReasLib.Analysis.Convex.SubdifferentialBounded
import ReasLib.Analysis.Convex.Subdifferential.RelativeInteriorSupport
import ReasLib.Order.Filter.Subsequence
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subdifferentials of Legendre functions

For a lower semicontinuous proper convex function on a finite real coordinate space,
essential smoothness is equivalent to each subdifferential having at most one element.
Under essential smoothness, the subdifferential is empty off the interior of the
effective domain, and its unique selection is continuous on that interior. Uniqueness
in both directions of the subgradient relation characterizes Legendre type there.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 26.
-/

public section

open Filter Set
open scoped Topology

namespace ReasLib

variable {n : ℕ} {f : (Fin n → ℝ) → EReal}

private noncomputable def coordinateDual (n : ℕ) :
    (Fin n → ℝ) ≃L[ℝ] StrongDual ℝ (Fin n → ℝ) :=
  ((dotProductEquiv ℝ (Fin n)).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

private theorem coordinateDual_mem {x u : Fin n → ℝ} (hf : (effective_domain f).Nonempty) :
    coordinateDual n u ∈ strongDualSubdifferential f x ↔
      dotProductEquiv ℝ (Fin n) u ∈ subgradientInequalitySet f x := by
  rw [subgradientInequalitySet_eq_subdifferential_of_nonempty_domain hf]
  rfl

private theorem domain_nonempty (hf : IsJensenProperConvex f) :
    (effective_domain f).Nonempty := by
  obtain ⟨x, hx⟩ := hf.1.2
  exact ⟨x, mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hx)⟩

private theorem real_support (hbot : ∀ x, f x ≠ ⊥)
    {x y : Fin n → ℝ} {g : Module.Dual ℝ (Fin n → ℝ)}
    (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f)
    (hg : g ∈ subgradientInequalitySet f x) :
    (f x).toReal + g (y - x) ≤ (f y).toReal := by
  have h := (mem_subgradientInequalitySet.mp hg) y
  rw [← EReal.coe_toReal (mem_effective_domain.mp hx).ne (hbot x),
    ← EReal.coe_toReal (mem_effective_domain.mp hy).ne (hbot y), ← EReal.coe_add] at h
  exact EReal.coe_le_coe_iff.mp h

private theorem mem_support_of_real_support (hbot : ∀ x, f x ≠ ⊥)
    {x : Fin n → ℝ} {g : Module.Dual ℝ (Fin n → ℝ)} (hx : x ∈ effective_domain f)
    (hg : ∀ y ∈ effective_domain f, (f x).toReal + g (y - x) ≤ (f y).toReal) :
    g ∈ subgradientInequalitySet f x := by
  apply mem_subgradientInequalitySet.mpr
  intro y
  by_cases hy : y ∈ effective_domain f
  · rw [← EReal.coe_toReal (mem_effective_domain.mp hx).ne (hbot x),
      ← EReal.coe_toReal (mem_effective_domain.mp hy).ne (hbot y), ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.mpr (hg y hy)
  · have hyt : f y = ⊤ := by
      simpa only [mem_effective_domain, lt_top_iff_ne_top, not_not] using hy
    rw [hyt]
    exact le_top

private theorem limit_mem (hd : (effective_domain f).Nonempty) (hf : LowerSemicontinuous f)
    {xs gs : ℕ → Fin n → ℝ} {x g : Fin n → ℝ}
    (hm : ∀ i, dotProductEquiv ℝ (Fin n) (gs i) ∈ subgradientInequalitySet f (xs i))
    (hx : Tendsto xs atTop (𝓝 x)) (hg : Tendsto gs atTop (𝓝 g)) :
    dotProductEquiv ℝ (Fin n) g ∈ subgradientInequalitySet f x :=
  (coordinateDual_mem hd).mp <|
    mem_strongDualSubdifferential_of_tendsto_subgradient_sequences f hf
      (fun i => coordinateDual n (gs i)) xs (fun i => (coordinateDual_mem hd).mpr (hm i))
      ((coordinateDual n).continuous.continuousAt.tendsto.comp hg) hx

private theorem mem_interior_of_rightUnique (hf : IsJensenProperConvex f)
    (hu : Relator.RightUnique (fun x u => u ∈ subgradientInequalitySet f x))
    {x : Fin n → ℝ} {g : Module.Dual ℝ (Fin n → ℝ)} (hg : g ∈ subgradientInequalitySet f x) :
    x ∈ interior (effective_domain f) := by
  by_contra hx
  have hp := properConvexFunctionOn_univ_of_jensen f hf
  have hc := (convexFunctionOn_univ_iff_is_convex_function f).mp hp.1
  have hd := domain_nonempty hf
  obtain ⟨p, hpne, hpmax⟩ := supporting_hyperplane_of_not_mem_interior hd
    (effective_domain_convex_of_is_convex_function hc) hx
  have hx' := (mem_subdifferential_iff_mem_inequalitySet.mp (by
    rwa [← subgradientInequalitySet_eq_subdifferential_of_nonempty_domain hd])).1
  have hg' : g + p.toLinearMap ∈ subgradientInequalitySet f x := by
    apply mem_support_of_real_support hf.1.1 hx'
    intro y hy
    have hs := real_support hf.1.1 hx' hy hg
    change (f x).toReal + (g (y - x) + p (y - x)) ≤ (f y).toReal
    rw [map_sub p]
    linarith [hpmax y hy]
  have heq : g + p.toLinearMap = g := hu hg' hg
  apply hpne
  ext y
  have he := congrArg (fun q : Module.Dual ℝ (Fin n → ℝ) => q y) heq
  change g y + p y = g y at he
  change p y = 0
  linarith

/-- The supporting-slope fiber of an essentially smooth function is empty outside
the interior of its effective domain. -/
theorem IsEssentiallySmooth.subgradient_eq_empty_of_not_mem_interior
    (hs : IsEssentiallySmooth f) (x : Fin n → ℝ)
    (hx : x ∉ interior (effectiveDomain Set.univ f)) :
    subgradientInequalitySet f x = ∅ := by
  classical
  obtain ⟨hp, hInt, grad, hm, _, hblow⟩ := hs
  rw [effectiveDomain_univ_eq_effective_domain] at hInt hm hblow hx
  have hd : (effective_domain f).Nonempty :=
    hInt.mono interior_subset
  have hbot (z) := hp.2.2 z (mem_univ z)
  have hc := effective_domain_convex_of_is_convex_function
    ((convexFunctionOn_univ_iff_is_convex_function f).mp hp.1)
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hpMem
  have hxD : x ∈ effective_domain f := by
    rw [subgradientInequalitySet_eq_subdifferential_of_nonempty_domain hd] at hpMem
    exact (mem_subdifferential_iff_mem_inequalitySet.mp hpMem).1
  have hxF : x ∈ frontier (interior (effective_domain f)) := by
    refine ⟨?_, by simpa only [interior_interior] using hx⟩
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hInt]
    exact subset_closure hxD
  obtain ⟨y, hy⟩ := hInt
  let t : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  have ht (k) : 0 < t k := by dsimp [t]; positivity
  have ht' (k) : t k < 1 := by
    dsimp [t]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  let z : ℕ → Fin n → ℝ := fun k => (1 - t k) • x + t k • y
  have hz (k) : z k ∈ interior (effective_domain f) :=
    hc.openSegment_self_interior_subset_interior hxD hy
      ⟨1 - t k, t k, sub_pos.mpr (ht' k), ht k, by ring, rfl⟩
  have htlim : Tendsto t atTop (𝓝 0) := by
    simpa only [t, one_div, Function.comp_apply, Function.comp_def] using
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have hzlim : Tendsto z atTop (𝓝 x) := by
    simpa [z] using (((tendsto_const_nhds (f := atTop) (x := (1 : ℝ))).sub htlim).smul_const x).add
      (htlim.smul_const y)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr
  let e : Fin n → (Fin n → ℝ) := fun i => Pi.single i 1
  have he (i) : ‖e i‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (x := e i) (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro j
    by_cases h : j = i
    · subst j
      simp [e]
    · simp [e, Pi.single_eq_of_ne h]
  have hplus (i) : y + δ • e i ∈ effective_domain f := by
    apply interior_subset (hball _)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hδ]
    have := mul_le_mul_of_nonneg_left (he i) hδ.le
    dsimp [δ] at *
    linarith
  have hminus (i) : y - δ • e i ∈ effective_domain f := by
    apply interior_subset (hball _)
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos hδ]
    have := mul_le_mul_of_nonneg_left (he i) hδ.le
    dsimp [δ] at *
    linarith
  have hshift (k) : z k - x = t k • (y - x) := by
    dsimp [z]
    module
  have hshift' (k) : y - z k = (1 - t k) • (y - x) := by
    dsimp [z]
    module
  let g := fun k => dotProductEquiv ℝ (Fin n) (grad (z k))
  let P := |p (y - x)|
  have hlower (k) : (f x).toReal - P ≤ (f (z k)).toReal := by
    have h₁ := real_support hbot hxD (interior_subset (hz k)) hpMem
    rw [hshift, map_smul, smul_eq_mul] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (neg_abs_le (p (y - x))) (ht k).le
    have h₃ := mul_le_mul_of_nonneg_right (ht' k).le (abs_nonneg (p (y - x)))
    dsimp [P]
    linarith
  have hrad (k) : -P ≤ g k (y - z k) := by
    have h₁ := real_support hbot hxD (interior_subset (hz k)) hpMem
    have h₂ := real_support hbot (interior_subset (hz k)) hxD (hm _ (hz k))
    rw [show x - z k = -(z k - x) by abel, map_neg, hshift, map_smul, smul_eq_mul] at h₂
    rw [hshift, map_smul, smul_eq_mul] at h₁
    have h₃ : p (y - x) ≤ g k (y - x) := by
      apply le_of_mul_le_mul_left _ (ht k)
      dsimp [g]
      linarith
    rw [hshift', map_smul, smul_eq_mul]
    have h₄ := mul_le_mul_of_nonneg_left ((neg_abs_le (p (y - x))).trans h₃)
      (sub_nonneg.mpr (ht' k).le)
    have h₅ := mul_le_mul_of_nonneg_right (show 1 - t k ≤ 1 by linarith [ht k])
      (abs_nonneg (p (y - x)))
    dsimp [P]
    linarith
  let bound : Fin n → ℝ := fun i =>
    (|(f (y + δ • e i)).toReal - (f x).toReal| +
      |(f (y - δ • e i)).toReal - (f x).toReal| + 2 * P) / δ
  have hbound (i) : 0 ≤ bound i := by dsimp [bound, P]; positivity
  have hcoords (k) (i) : |grad (z k) i| ≤ bound i := by
    have h₁ := real_support hbot (interior_subset (hz k)) (hplus i) (hm _ (hz k))
    have h₂ := real_support hbot (interior_subset (hz k)) (hminus i) (hm _ (hz k))
    change (f (z k)).toReal + g k (y + δ • e i - z k) ≤ _ at h₁
    change (f (z k)).toReal + g k (y - δ • e i - z k) ≤ _ at h₂
    rw [show y + δ • e i - z k = (y - z k) + δ • e i by abel,
      map_add, map_smul, smul_eq_mul] at h₁
    rw [show y - δ • e i - z k = (y - z k) - δ • e i by abel,
      map_sub, map_smul, smul_eq_mul] at h₂
    have hgi : g k (e i) = grad (z k) i := by
      simp [g, e, dotProductEquiv, dotProduct, Pi.single_apply]
    rw [hgi] at h₁ h₂
    rw [abs_le]
    constructor
    · apply (neg_le.mpr ((le_div_iff₀ hδ).mpr _))
      nlinarith [h₂, hlower k, hrad k,
        le_abs_self ((f (y - δ • e i)).toReal - (f x).toReal),
        abs_nonneg ((f (y + δ • e i)).toReal - (f x).toReal)]
    · apply (le_div_iff₀ hδ).mpr
      nlinarith [h₁, hlower k, hrad k,
        le_abs_self ((f (y + δ • e i)).toReal - (f x).toReal),
        abs_nonneg ((f (y - δ • e i)).toReal - (f x).toReal)]
  let R := ∑ i, bound i
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ => hbound i
  have hnorm (k) : ‖grad (z k)‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg (x := grad (z k)) hR).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact (hcoords k i).trans (Finset.single_le_sum (fun j _ => hbound j) (Finset.mem_univ i))
  obtain ⟨k, hk⟩ := eventually_atTop.mp (tendsto_atTop.mp (hblow z x hz hzlim hxF) (R + 1))
  linarith [hk k le_rfl, hnorm k]

/-- For a lower semicontinuous proper convex function on a finite real coordinate
space, every supporting-slope fiber is subsingleton exactly when the function is
essentially smooth. -/
theorem subgradient_rightUnique_iff_essentiallySmooth
    (f : (Fin n → ℝ) → EReal) (hf : IsJensenProperConvex f) (hl : LowerSemicontinuous f) :
    Relator.RightUnique (fun x u => u ∈ subgradientInequalitySet f x) ↔ IsEssentiallySmooth f := by
  classical
  have hd := domain_nonempty hf
  have hp := properConvexFunctionOn_univ_of_jensen f hf
  have hc := (convexFunctionOn_univ_iff_is_convex_function f).mp hp.1
  constructor
  · intro hu
    obtain ⟨x, _, g, hg⟩ := exists_subdifferentiable_point_in_effective_domain_of_convex f hc hd
    have hx : x ∈ interior (effective_domain f) :=
      mem_interior_of_rightUnique hf hu (mem_subdifferential_iff_mem_inequalitySet.mp hg).2
    have hex : ∀ x ∈ interior (effective_domain f), ∃ u : Fin n → ℝ,
        dotProductEquiv ℝ (Fin n) u ∈ subgradientInequalitySet f x := by
      intro y hy
      obtain ⟨v, hv⟩ := subdifferential_nonempty_at_interior_point f y hc hy
      obtain ⟨u, rfl⟩ := (dotProductEquiv ℝ (Fin n)).surjective v
      exact ⟨u, (mem_subdifferential_iff_mem_inequalitySet.mp hv).2⟩
    let grad : (Fin n → ℝ) → (Fin n → ℝ) :=
      fun y => if hy : y ∈ interior (effective_domain f) then (hex y hy).choose else 0
    have hm : ∀ y ∈ interior (effective_domain f),
        dotProductEquiv ℝ (Fin n) (grad y) ∈ subgradientInequalitySet f y := by
      intro y hy
      simpa [grad, hy] using (hex y hy).choose_spec
    unfold IsEssentiallySmooth
    dsimp
    rw [effectiveDomain_univ_eq_effective_domain]
    refine ⟨hp, ⟨x, hx⟩, grad, hm, fun {_ _} hy hv =>
      (dotProductEquiv ℝ (Fin n)).injective (hu hv (hm _ hy)), ?_⟩
    intro xs y hxs hlim hfront
    by_contra! hn
    rw [tendsto_atTop] at hn
    obtain ⟨R, hR⟩ := not_forall.mp hn
    have hfreq : ∃ᶠ k in atTop, ‖grad (xs k)‖ < R := by
      simpa only [Filter.Frequently, not_lt] using hR
    obtain ⟨φ, hφ, hφR⟩ := extraction_of_frequently_atTop hfreq
    have hball (i) : grad (xs (φ i)) ∈ Metric.closedBall (0 : Fin n → ℝ) R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using (hφR i).le
    obtain ⟨v, _, ψ, hψ, hψlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hball
    have hv := limit_mem hd hl (fun i => hm (xs (φ (ψ i))) (hxs _))
      (hlim.comp (hφ.comp hψ).tendsto_atTop) hψlim
    exact hfront.2 (by simpa only [interior_interior] using mem_interior_of_rightUnique hf hu hv)
  · intro hs x u v hu hv
    by_cases hx : x ∈ interior (effectiveDomain Set.univ f)
    · obtain ⟨_, _, grad, _, huniq, _⟩ := hs
      obtain ⟨a, rfl⟩ := (dotProductEquiv ℝ (Fin n)).surjective u
      obtain ⟨b, rfl⟩ := (dotProductEquiv ℝ (Fin n)).surjective v
      rw [huniq hx hu, huniq hx hv]
    · simpa [hs.subgradient_eq_empty_of_not_mem_interior x hx] using hu

/-- A coordinate selection of supporting slopes of a lower semicontinuous essentially
smooth function is continuous on the interior of its effective domain. -/
theorem IsEssentiallySmooth.continuousOn_subgradientSelection
    (hs : IsEssentiallySmooth f) (hl : LowerSemicontinuous f)
    {grad : (Fin n → ℝ) → (Fin n → ℝ)}
    (hm : ∀ x ∈ interior (effectiveDomain Set.univ f),
      dotProductEquiv ℝ (Fin n) (grad x) ∈ subgradientInequalitySet f x) :
    ContinuousOn grad (interior (effectiveDomain Set.univ f)) := by
  obtain ⟨hp, hInt, sel, _, hu, _⟩ := hs
  rw [effectiveDomain_univ_eq_effective_domain] at hInt hu hm ⊢
  have hd : (effective_domain f).Nonempty := hInt.mono interior_subset
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro xs hxs
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hsub : Metric.closedBall x (r / 2) ⊆ interior (effective_domain f) := by
    intro y hy
    exact hball (Metric.closedBall_subset_ball (half_lt_self hr) hy)
  have hb := subdifferential_biUnion_isBounded_of_isCompact_subset_interior f _
    (fun y _ => hp.2.2 y (mem_univ y)) ((convexFunctionOn_univ_iff_is_convex_function f).mp hp.1)
    (isCompact_closedBall x (r / 2)) hsub
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ (Fin n → ℝ))).mp hb
  have hev : ∀ᶠ i in atTop, xs i ∈ Metric.closedBall x (r / 2) :=
    hxs.eventually (Metric.closedBall_mem_nhds x (half_pos hr))
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hns.eventually hev)
  have hseq (i) := hN (i + N) (by omega)
  have hbound (i) : coordinateDual n (grad (xs (ns (i + N)))) ∈
      Metric.closedBall (0 : StrongDual ℝ (Fin n → ℝ)) R :=
    hR (mem_iUnion₂.mpr ⟨_, hseq i, (coordinateDual_mem hd).mpr (hm _ (hsub (hseq i)))⟩)
  obtain ⟨v, _, ψ, hψ, hψlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hbound
  let φ := (fun i : ℕ => i + N) ∘ ψ
  have hφ : StrictMono φ := (strictMono_id.add_const N).comp hψ
  have hlim : Tendsto (fun i => grad (xs (ns (φ i)))) atTop
      (𝓝 ((coordinateDual n).symm v)) := by
    simpa [φ, Function.comp_def] using
      (coordinateDual n).symm.continuous.continuousAt.tendsto.comp hψlim
  have hvm := limit_mem hd hl (fun i => hm _ (hsub (hseq (ψ i))))
    (hxs.comp (hns.comp hφ.tendsto_atTop)) hlim
  have heq := (hu hx hvm).trans (hu hx (hm x hx)).symm
  exact ⟨φ, heq ▸ hlim⟩

/-- The supporting-slope graph of a lower semicontinuous proper convex function
on a finite real coordinate space is unique in both directions exactly when the
function is of Legendre type on the interior of its effective domain. -/
theorem biUnique_subgradient_iff_legendreTypeOn_interior
    (f : (Fin n → ℝ) → EReal) (hf : IsJensenProperConvex f) (hl : LowerSemicontinuous f) :
    let C : Set (Fin n → ℝ) := interior (effectiveDomain Set.univ f)
    Relator.BiUnique (fun x u => u ∈ subgradientInequalitySet f x) ↔ IsLegendreTypeOn C f := by
  dsimp only
  have hpack := legendreTypeOn_interior_iff f hf
  dsimp only at hpack
  rw [hpack]
  let C := interior (effective_domain f)
  rw [effectiveDomain_univ_eq_effective_domain]
  have hp := properConvexFunctionOn_univ_of_jensen f hf
  have hc : ConvexOn ℝ C (fun x => (f x).toReal) := by
    have hc' := convexOn_toReal_effectiveDomain hp
    rw [effectiveDomain_univ_eq_effective_domain] at hc'
    exact hc'.subset interior_subset hc'.1.interior
  have hsm := subgradient_rightUnique_iff_essentiallySmooth f hf hl
  constructor
  · intro hu
    have hs := hsm.mp hu.2
    refine ⟨⟨hc.1, ?_⟩, hs⟩
    intro x hx y hy hxy a b ha hb hab
    let z := a • x + b • y
    have hz : z ∈ C := hc.1 hx hy ha.le hb.le hab
    have hj := hc.2 hx hy ha.le hb.le hab
    refine lt_of_le_of_ne hj ?_
    intro he
    obtain ⟨_, _, grad, hm, _, _⟩ := hs
    rw [effectiveDomain_univ_eq_effective_domain] at hm
    let p := dotProductEquiv ℝ (Fin n) (grad z)
    have hpz := hm z hz
    have hpx := real_support hf.1.1 (interior_subset hz) (interior_subset hx) hpz
    have hpy := real_support hf.1.1 (interior_subset hz) (interior_subset hy) hpz
    change (f z).toReal + p (x - z) ≤ _ at hpx
    change (f z).toReal + p (y - z) ≤ _ at hpy
    have hlin : a * p (x - z) + b * p (y - z) = 0 := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
      have hv : a • (x - z) + b • (y - z) = 0 := by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, sub_self]
      simp [hv]
    have hex : (f z).toReal + p (x - z) = (f x).toReal := by
      apply le_antisymm hpx
      by_contra! hn
      have h₁ := mul_lt_mul_of_pos_left hn ha
      have h₂ := mul_le_mul_of_nonneg_left hpy hb.le
      change (f z).toReal = a * (f x).toReal + b * (f y).toReal at he
      have hsum := congrArg (· * (f z).toReal) hab
      nlinarith [mul_add a (f z).toReal (p (x - z)), mul_add b (f z).toReal (p (y - z)),
        add_mul a b (f z).toReal]
    have hey : (f z).toReal + p (y - z) = (f y).toReal := by
      change (f z).toReal = a * (f x).toReal + b * (f y).toReal at he
      apply (mul_right_inj' hb.ne').mp
      have hsum := congrArg (· * (f z).toReal) hab
      nlinarith [mul_add a (f z).toReal (p (x - z)), mul_add b (f z).toReal (p (y - z)),
        add_mul a b (f z).toReal, congrArg (a * ·) hex]
    have hmove (w : Fin n → ℝ) (hw : w ∈ C)
        (heq : (f z).toReal + p (w - z) = (f w).toReal) :
        p ∈ subgradientInequalitySet f w := by
      apply mem_support_of_real_support hf.1.1 (interior_subset hw)
      intro v hv
      have hv' := real_support hf.1.1 (interior_subset hz) hv hpz
      change (f z).toReal + p (v - z) ≤ _ at hv'
      rw [← heq, add_assoc, ← map_add, show w - z + (v - w) = v - z by abel]
      exact hv'
    exact hxy (hu.1 (hmove x hx hex) (hmove y hy hey))
  · rintro ⟨hstrict, hs⟩
    refine ⟨?_, hsm.mpr hs⟩
    intro x y p hx hy
    have hinter (w : Fin n → ℝ) (hw : p ∈ subgradientInequalitySet f w) : w ∈ C := by
      by_contra hn
      have he := hs.subgradient_eq_empty_of_not_mem_interior w
        (by rwa [effectiveDomain_univ_eq_effective_domain])
      simpa [he] using hw
    have hx' := hinter x hx
    have hy' := hinter y hy
    by_contra hne
    let z := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
    have hz : z ∈ C := hstrict.1 hx' hy' (by norm_num) (by norm_num) (by norm_num)
    have hlt := hstrict.2 hx' hy' hne (show 0 < (1 / 2 : ℝ) by norm_num)
      (show 0 < (1 / 2 : ℝ) by norm_num) (by norm_num)
    have h₁ := real_support hf.1.1 (interior_subset hx') (interior_subset hy') hx
    have h₂ := real_support hf.1.1 (interior_subset hy') (interior_subset hx') hy
    have h₃ := real_support hf.1.1 (interior_subset hx') (interior_subset hz) hx
    rw [show x - y = -(y - x) by abel, map_neg] at h₂
    rw [show z - x = (1 / 2 : ℝ) • (y - x) by dsimp [z]; module,
      map_smul, smul_eq_mul] at h₃
    change (f z).toReal < (1 / 2 : ℝ) * (f x).toReal + (1 / 2 : ℝ) * (f y).toReal at hlt
    linarith

/-- A proper convex function with subsingleton supporting-slope fibers admits a coordinate
selection of the unique slopes throughout the interior of its effective domain. -/
theorem exists_interiorSubgradientSelection_of_rightUnique
    (f : (Fin n → ℝ) → EReal) (hf : IsJensenProperConvex f)
    (hu : Relator.RightUnique (fun x u => u ∈ subgradientInequalitySet f x)) :
    ∃ grad : (Fin n → ℝ) → (Fin n → ℝ),
      (∀ x ∈ interior (effectiveDomain Set.univ f),
        dotProductEquiv ℝ (Fin n) (grad x) ∈ subgradientInequalitySet f x) ∧
      ∀ ⦃x u⦄, x ∈ interior (effectiveDomain Set.univ f) →
        dotProductEquiv ℝ (Fin n) u ∈ subgradientInequalitySet f x → u = grad x := by
  classical
  have hp := properConvexFunctionOn_univ_of_jensen f hf
  have hex (x) (hx : x ∈ interior (effectiveDomain Set.univ f)) :
      ∃ u : Fin n → ℝ, dotProductEquiv ℝ (Fin n) u ∈ subgradientInequalitySet f x := by
    obtain ⟨v, hv⟩ := ((ERealConvex.subdifferential_domain_spec f hp x).2.2.1.mpr hx).1
    obtain ⟨u, rfl⟩ := (dotProductEquiv ℝ (Fin n)).surjective v
    exact ⟨u, hv⟩
  let grad (x : Fin n → ℝ) :=
    if hx : x ∈ interior (effectiveDomain Set.univ f) then (hex x hx).choose else 0
  have hm (x) (hx : x ∈ interior (effectiveDomain Set.univ f)) :
      dotProductEquiv ℝ (Fin n) (grad x) ∈ subgradientInequalitySet f x := by
    simpa [grad, hx] using (hex x hx).choose_spec
  exact ⟨grad, hm, fun {_ _} hx hv => (dotProductEquiv ℝ (Fin n)).injective (hu hv (hm _ hx))⟩

/-- A proper convex function with subsingleton supporting-slope fibers has empty fibers
outside the interior of its effective domain. -/
theorem subgradient_eq_empty_of_rightUnique_of_not_mem_interior
    (f : (Fin n → ℝ) → EReal) (hf : IsJensenProperConvex f)
    (hu : Relator.RightUnique (fun x u => u ∈ subgradientInequalitySet f x))
    (x : Fin n → ℝ) (hx : x ∉ interior (effectiveDomain Set.univ f)) :
    subgradientInequalitySet f x = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro u hm
  exact hx (by simpa only [effectiveDomain_univ_eq_effective_domain] using
    mem_interior_of_rightUnique hf hu hm)

/-- For a lower semicontinuous proper convex function with subsingleton supporting-slope
fibers, the norms of any interior slope selection tend to infinity along sequences
approaching the frontier of the interior of the effective domain. -/
theorem subgradient_norm_tendsto_atTop_of_rightUnique
    (f : (Fin n → ℝ) → EReal) (hf : IsJensenProperConvex f) (hl : LowerSemicontinuous f)
    (hu : Relator.RightUnique (fun x u => u ∈ subgradientInequalitySet f x))
    {grad : (Fin n → ℝ) → (Fin n → ℝ)}
    (hm : ∀ x ∈ interior (effectiveDomain Set.univ f),
      dotProductEquiv ℝ (Fin n) (grad x) ∈ subgradientInequalitySet f x)
    (xs : ℕ → Fin n → ℝ) (x : Fin n → ℝ)
    (hxs : ∀ i, xs i ∈ interior (effectiveDomain Set.univ f))
    (hx : Tendsto xs atTop (𝓝 x))
    (hfront : x ∈ frontier (interior (effectiveDomain Set.univ f))) :
    Tendsto (fun i => ‖grad (xs i)‖) atTop atTop := by
  by_contra hn
  obtain ⟨R, _, φ, hφ, hφR⟩ :=
    exists_bounded_subsequence_of_not_tendsto_atTop (fun i => ‖grad (xs i)‖)
      (fun _ => norm_nonneg _) hn
  have hball (i) : grad (xs (φ i)) ∈ Metric.closedBall (0 : Fin n → ℝ) R := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hφR i
  obtain ⟨g, _, ψ, hψ, hg⟩ := (isCompact_closedBall _ _).tendsto_subseq hball
  have hmem := limit_mem (domain_nonempty hf) hl
    (fun i => hm (xs (φ (ψ i))) (hxs _)) (hx.comp (hφ.comp hψ).tendsto_atTop) hg
  have hempty := subgradient_eq_empty_of_rightUnique_of_not_mem_interior f hf hu x
    (by simpa only [interior_interior] using hfront.2)
  rw [hempty] at hmem
  exact hmem

/-- The supporting-slope fibers of an essentially smooth function are singletons
on the interior of its effective domain, given by one coordinate selection. -/
theorem IsEssentiallySmooth.exists_subgradient_eq_singleton_on_interior
    (hs : IsEssentiallySmooth f) :
    ∃ grad : (Fin n → ℝ) → (Fin n → ℝ),
      ∀ x ∈ interior (effectiveDomain Set.univ f),
        subgradientInequalitySet f x = {dotProductEquiv ℝ (Fin n) (grad x)} := by
  obtain ⟨_, _, grad, hm, hu, _⟩ := hs
  refine ⟨grad, fun x hx => ?_⟩
  ext u
  obtain ⟨v, rfl⟩ := (dotProductEquiv ℝ (Fin n)).surjective u
  exact ⟨fun hv => Set.mem_singleton_iff.mpr (congrArg _ (hu hx hv)),
    fun hv => by
      have heq := Set.mem_singleton_iff.mp hv
      rw [heq]
      exact hm x hx⟩

/-- A lower semicontinuous proper convex function is essentially smooth exactly when
all its supporting-slope fibers are subsingleton. Under essential smoothness, one
coordinate selection describes all interior singleton fibers, and every exterior fiber
is empty. -/
theorem subdifferential_singleValued_iff_essentiallySmooth
    (f : (Fin n → ℝ) → EReal) (hf : IsJensenProperConvex f)
    (hf_closed : LowerSemicontinuous f) :
    ((∀ x, (subgradientInequalitySet f x).Subsingleton) ↔ IsEssentiallySmooth f) ∧
      (IsEssentiallySmooth f →
        ∃ grad : (Fin n → ℝ) → (Fin n → ℝ),
          (∀ x ∈ interior (effectiveDomain Set.univ f),
            subgradientInequalitySet f x = {dotProductEquiv ℝ (Fin n) (grad x)}) ∧
          ∀ x ∉ interior (effectiveDomain Set.univ f),
            subgradientInequalitySet f x = ∅) := by
  have hiff := subgradient_rightUnique_iff_essentiallySmooth f hf hf_closed
  constructor
  · constructor
    · intro hs
      apply hiff.mp
      intro x u v hu hv
      exact hs x hu hv
    · intro hs x u hu v hv
      exact hiff.mpr hs hu hv
  · intro hs
    obtain ⟨grad, hgrad⟩ := hs.exists_subgradient_eq_singleton_on_interior
    exact ⟨grad, hgrad, hs.subgradient_eq_empty_of_not_mem_interior⟩

end ReasLib
