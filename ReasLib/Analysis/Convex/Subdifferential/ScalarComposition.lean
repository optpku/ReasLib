/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: Y. Nesterov, Lectures on Convex Optimization, Lemma 3.1.8.
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.WithTop
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Basic
import ReasLib.Analysis.Convex.ScalarMultiplier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Subgradients of a scalar convex composition

For the forward inclusion, minimize the outer function minus a supporting functional
subject to the epigraph inequality for the inner function. A scalar multiplier recovers
both supporting inequalities. The reverse inclusion uses nonnegativity of that multiplier.
-/

public section

open scoped WithTopConvexAnalysis Pointwise
open Set

noncomputable section

namespace WithTopConvexAnalysis

variable {V : Type*}

/-- Compose two extended-valued functions, sending points outside the inner domain to +∞. -/
def scalarComp (φ : ℝ → WithTop ℝ) (ψ : V → WithTop ℝ) : V → WithTop ℝ :=
  fun z => if z ∈ dom ψ then φ (withTopRealPart ψ z) else ⊤

variable {φ : ℝ → WithTop ℝ} {ψ : V → WithTop ℝ} {x : V}

theorem scalarComp_apply_of_mem_dom (hx : x ∈ dom ψ) :
    scalarComp φ ψ x = φ (withTopRealPart ψ x) := by
  simp [scalarComp, hx]

theorem scalarComp_dom :
    x ∈ dom (scalarComp φ ψ) ↔ x ∈ dom ψ ∧ withTopRealPart ψ x ∈ dom φ := by
  by_cases hx : x ∈ dom ψ <;> simp [scalarComp, hx] at *

theorem scalarComp_realPart (hx : x ∈ dom (scalarComp φ ψ)) :
    withTopRealPart (scalarComp φ ψ) x = withTopRealPart φ (withTopRealPart ψ x) := by
  obtain ⟨hxψ, hxφ⟩ := scalarComp_dom.mp hx
  apply WithTop.coe_eq_coe.mp
  rw [coe_withTopRealPart hx, scalarComp_apply_of_mem_dom hxψ, coe_withTopRealPart hxφ]

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Rewrite subgradient membership as a real-valued inequality on the effective domain. -/
theorem mem_subdifferential_iff_inner_le {v : V} (hx : x ∈ dom ψ) :
    v ∈ ∂ ψ(x) ↔ ∀ y ∈ dom ψ,
      inner ℝ v (y - x) ≤ withTopRealPart ψ y - withTopRealPart ψ x := by
  rw [mem_subdifferential_iff, IsSubgradientAt, and_iff_right hx]
  constructor
  · intro h y hy
    have hi := h hy
    rw [← coe_withTopRealPart hy, ← coe_withTopRealPart hx, ← WithTop.coe_add] at hi
    exact le_sub_iff_add_le'.mpr (WithTop.coe_le_coe.mp hi)
  · intro h y hy
    rw [← coe_withTopRealPart hy, ← coe_withTopRealPart hx, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (le_sub_iff_add_le'.mp (h y hy))

private theorem eq_zero_of_inner_nonpos_on_dom {v : V}
    (hx : x ∈ interior (dom ψ)) (h : ∀ z ∈ dom ψ, inner ℝ v (z - x) ≤ 0) : v = 0 := by
  by_contra hv
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t := (ε / 2) / ‖v‖
  have ht : 0 < t := by unfold t; positivity
  have hm : x + t • v ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.le, show t * ‖v‖ = ε / 2 from div_mul_cancel₀ _ hn.ne']
    linarith
  have hi := h _ (hb hm)
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hi
  exact hi.not_gt (by positivity)

private theorem inner_real_eq_product (a b : ℝ) : inner ℝ a b = a * b := by
  simp [RCLike.inner_apply, mul_comm]

/-- A subgradient of the composition admits a factorization by a nonnegative
outer subgradient. The strict feasibility condition is a scalar Slater condition. -/
theorem exists_subgradient_factor_of_mem_scalarComp
    (hψ : ConvexOn ℝ (dom ψ) (withTopRealPart ψ))
    (hφ : ConvexOn ℝ (dom φ) (withTopRealPart φ))
    (horder : ∀ y ∈ dom ψ, ∀ t ∈ dom φ, withTopRealPart ψ y ≤ t →
      φ (withTopRealPart ψ y) ≤ φ t)
    (hstrict : ∃ y ∈ dom ψ, ∃ t ∈ dom φ, withTopRealPart ψ y < t)
    (hx : x ∈ interior (dom ψ)) (hex : (∂ ψ(x)).Nonempty)
    {v : V} (hv : v ∈ ∂ (scalarComp φ ψ)(x)) :
    ∃ r ∈ ∂ φ((withTopRealPart ψ x)), 0 ≤ r ∧ ∃ g ∈ ∂ ψ(x), r • g = v := by
  have hx' := (mem_subdifferential_iff.mp hv).mem_dom
  obtain ⟨hxψ, hxφ⟩ := scalarComp_dom.mp hx'
  let D := dom ψ ×ˢ dom φ
  let g := fun p : V × ℝ => withTopRealPart ψ p.1 - p.2
  let u := fun p : V × ℝ => inner ℝ v (p.1 - x) -
    (withTopRealPart φ p.2 - withTopRealPart φ (withTopRealPart ψ x))
  have hD : Convex ℝ D := hψ.1.prod hφ.1
  have hg : ConvexOn ℝ D g := by
    refine ⟨hD, fun p hp q hq a b ha hb hab => ?_⟩
    have h := hψ.2 hp.1 hq.1 ha hb hab
    simp only [g, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at h ⊢
    linarith
  have hu : ConcaveOn ℝ D u := by
    refine ⟨hD, fun p hp q hq a b ha hb hab => ?_⟩
    have h := hφ.2 hp.2 hq.2 ha hb hab
    simp only [u, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      inner_sub_right, inner_add_right, real_inner_smul_right, smul_eq_mul] at h ⊢
    linarith only [h, congrArg (fun t => t *
      (withTopRealPart φ (withTopRealPart ψ x) - inner ℝ v x)) hab]
  have h : ∀ z ∈ D, g z ≤ 0 → u z ≤ 0 := by
    rintro ⟨y,t⟩ ⟨hy, ht⟩ hle
    have hyt := horder y hy t ht (sub_nonpos.mp hle)
    have hyφ := mem_withTopEffectiveDomain_iff.mpr
      (hyt.trans_lt (mem_withTopEffectiveDomain_iff.mp ht))
    have hy' := scalarComp_dom.mpr ⟨hy,hyφ⟩
    have hsupport := (mem_subdifferential_iff_inner_le hx').mp hv y hy'
    rw [scalarComp_realPart hy', scalarComp_realPart hx'] at hsupport
    rw [← coe_withTopRealPart hyφ, ← coe_withTopRealPart ht] at hyt
    apply sub_nonpos.mpr
    exact hsupport.trans (sub_le_sub (WithTop.coe_le_coe.mp hyt) le_rfl)
  obtain ⟨z,hz,t,ht,hzt⟩ := hstrict
  obtain ⟨r,hr,hfactor⟩ := hg.exists_nonneg_multiplier_of_sublevel hu h
    ⟨(z,t), ⟨hz,ht⟩, sub_neg.mpr hzt⟩
  have hrφ : r ∈ ∂ φ((withTopRealPart ψ x)) := by
    refine (mem_subdifferential_iff_inner_le hxφ).mpr fun a ha => ?_
    have h := hfactor (x,a) ⟨hxψ,ha⟩
    simp only [u,g,sub_self,inner_zero_right] at h
    rw [inner_real_eq_product]
    linarith
  have hrψ : ∀ y ∈ dom ψ, inner ℝ v (y - x) ≤
      r * (withTopRealPart ψ y - withTopRealPart ψ x) := by
    intro y hy
    simpa only [u,g,sub_self,sub_zero] using
      hfactor (y,withTopRealPart ψ x) ⟨hy,hxφ⟩
  refine ⟨r,hrφ,hr,?_⟩
  rcases hr.eq_or_lt with hzero | hpos
  · obtain ⟨w,hw⟩ := hex
    have hv0 : v = 0 := eq_zero_of_inner_nonpos_on_dom hx
      (fun y hy => by simpa [← hzero] using hrψ y hy)
    exact ⟨w, hw, by rw [← hzero, zero_smul, hv0]⟩
  · refine ⟨r⁻¹ • v, (mem_subdifferential_iff_inner_le hxψ).mpr ?_,
        smul_inv_smul₀ hpos.ne' v⟩
    intro y hy
    rw [real_inner_smul_left, inv_mul_le_iff₀ hpos]
    exact hrψ y hy

/-- Nonnegative scalar subgradients preserve the direction of the inner inequality. -/
theorem smul_mem_subdifferential_scalarComp {r : ℝ} {w : V}
    (hrφ : r ∈ ∂ φ((withTopRealPart ψ x))) (hr : 0 ≤ r) (hw : w ∈ ∂ ψ(x)) :
    r • w ∈ ∂ (scalarComp φ ψ)(x) := by
  have hxψ := (mem_subdifferential_iff.mp hw).mem_dom
  have hxφ := (mem_subdifferential_iff.mp hrφ).mem_dom
  have hx := scalarComp_dom.mpr ⟨hxψ,hxφ⟩
  refine (mem_subdifferential_iff_inner_le hx).mpr fun y hy => ?_
  obtain ⟨hyψ,hyφ⟩ := scalarComp_dom.mp hy
  rw [scalarComp_realPart hy, scalarComp_realPart hx, real_inner_smul_left]
  have h := (mem_subdifferential_iff_inner_le hxφ).mp hrφ _ hyφ
  rw [inner_real_eq_product] at h
  exact (mul_le_mul_of_nonneg_left
    ((mem_subdifferential_iff_inner_le hxψ).mp hw y hyψ) hr).trans h

/-- Chain rule under a strict epigraph qualification. No closure or convex hull is needed. -/
theorem subdifferential_scalarComp_eq_smul_nonneg
    (hψ : ConvexOn ℝ (dom ψ) (withTopRealPart ψ))
    (hφ : ConvexOn ℝ (dom φ) (withTopRealPart φ))
    (horder : ∀ y ∈ dom ψ, ∀ t ∈ dom φ, withTopRealPart ψ y ≤ t →
      φ (withTopRealPart ψ y) ≤ φ t)
    (hstrict : ∃ y ∈ dom ψ, ∃ t ∈ dom φ, withTopRealPart ψ y < t)
    (hx : x ∈ interior (dom ψ)) (hex : (∂ ψ(x)).Nonempty) :
    ∂ (scalarComp φ ψ)(x) =
      (∂ φ((withTopRealPart ψ x)) ∩ Ici 0) • ∂ ψ(x) := by
  ext v
  rw [Set.mem_smul]
  constructor
  · intro hv
    obtain ⟨r,hrφ,hr,hw⟩ :=
      exists_subgradient_factor_of_mem_scalarComp hψ hφ horder hstrict hx hex hv
    exact ⟨r,⟨hrφ,hr⟩,hw⟩
  · rintro ⟨r,⟨hrφ,hr⟩,w,hw,rfl⟩
    exact smul_mem_subdifferential_scalarComp hrφ hr hw

/-- The set of all supporting vectors is convex, including at points outside the domain. -/
theorem convex_subdifferential (ψ : V → WithTop ℝ) (x : V) : Convex ℝ (∂ ψ(x)) := by
  intro v hv w hw a b ha hb hab
  have hx := (mem_subdifferential_iff.mp hv).mem_dom
  refine (mem_subdifferential_iff_inner_le hx).mpr fun y hy => ?_
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  refine (add_le_add
    (mul_le_mul_of_nonneg_left ((mem_subdifferential_iff_inner_le hx).mp hv y hy) ha)
    (mul_le_mul_of_nonneg_left ((mem_subdifferential_iff_inner_le hx).mp hw y hy) hb)).trans ?_
  rw [← add_mul,hab,one_mul]

end WithTopConvexAnalysis
