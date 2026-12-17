/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import ReasLib.Analysis.Convex.AsymptoticCone
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Bounded sublevels and stability under affine perturbations

Supporting vectors cannot grow without bound along a ray in a bounded range of
function values. In finite dimensions this excludes unbounded closed sublevels
for bounded-below functions whose supporting vectors diverge on every ray.
A bounded strict lower section then gives stability under small affine tilts.
-/

public section

open Set Filter

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {D : Set E} {F : E → ℝ}

/-- Test the support inequality at a small displacement from the base and at twice
the ray parameter. Adding the two tests cancels the terms parallel to the ray. -/
theorem ConvexOn.isBounded_sublevel_of_tendsto_norm_support
    [FiniteDimensional ℝ E] (hF : ConvexOn ℝ D F) (hD : IsOpen D)
    (hb : BddBelow (F '' D)) (g : E → E)
    (hs : ∀ p ∈ D, ∀ z ∈ D, inner ℝ (g p) (z - p) ≤ F z - F p)
    (hray : ∀ x ∈ D, ∀ d : E, d ≠ 0 → (∀ t : ℝ, 0 ≤ t → x + t • d ∈ D) →
      Tendsto (fun t : ℝ => ‖g (x + t • d)‖) atTop atTop)
    {a : ℝ} (hc : IsClosed {y | y ∈ D ∧ F y ≤ a}) :
    Bornology.IsBounded {y | y ∈ D ∧ F y ≤ a} := by
  apply (closed_convex_isBounded_iff_not_containsRay hc (hF.convex_le a)).mpr
  rintro ⟨x,d,hd,h⟩
  have hx : x ∈ D := by simpa using (h 0 le_rfl).1
  have hfx : ContinuousAt F x :=
    (hF.continuousOn_interior.continuousAt
      (isOpen_interior.mem_nhds (by rwa [hD.interior_eq])))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hD.mem_nhds hx) (hfx (gt_mem_nhds (lt_add_one (F x)))))
  obtain ⟨m,hm⟩ := hb
  let r := ε / 2
  have hr : 0 < r := by unfold r; positivity
  have htend := hray x hx d hd (fun t ht => (h t ht).1)
  obtain ⟨t,ht,hg,hbig⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((htend.eventually (eventually_gt_atTop 0)).and
      (htend.eventually (eventually_gt_atTop ((F x + 1 + a - 2 * m) / r))))).exists
  let p := x + t • d
  change 0 < ‖g p‖ at hg
  change _ < ‖g p‖ at hbig
  let u := (r / ‖g p‖) • g p
  have hu : ‖u‖ = r := by
    unfold u
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hg.ne']
  have hz := hball (show x + u ∈ Metric.ball x ε from by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hu]
    unfold r
    linarith)
  have hpu : inner ℝ (g p) u = r * ‖g p‖ := by
    unfold u
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc, div_mul_cancel₀ _ hg.ne']
  have h2 := h (2 * t) (by positivity)
  have hp : p ∈ D := (h t ht).1
  have hsum := add_le_add (hs p hp _ hz.1) (hs p hp _ h2.1)
  have hi : x + u - p + (x + (2 * t) • d - p) = u := by
    unfold p
    rw [mul_smul, two_smul]
    abel
  rw [← inner_add_right, hi, hpu] at hsum
  have hz' : F (x + u) < F x + 1 := hz.2
  have hm' : m ≤ F p := hm (mem_image_of_mem F hp)
  linarith only [hz', h2.2, hm', hsum, (div_lt_iff₀ hr).mp hbig]

/-- Boundedness at a single level strictly above a feasible value protects boundedness
below against sufficiently small linear perturbations. -/
theorem ConvexOn.exists_pos_bddBelow_sub_inner_of_isBounded_sublevel
    (hF : ConvexOn ℝ D F) (hb : BddBelow (F '' D)) {x : E} (hx : x ∈ D)
    (hA : Bornology.IsBounded {y | y ∈ D ∧ F y ≤ F x + 1}) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : E, ‖v‖ ≤ ε →
      BddBelow ((fun y => F y - inner ℝ v y) '' D) := by
  obtain ⟨m,hm⟩ := hb
  obtain ⟨R,hR⟩ := hA.subset_ball x
  have hRx := hR (show x ∈ {y | y ∈ D ∧ F y ≤ F x + 1} from ⟨hx,by linarith⟩)
  have hpos : 0 < R := by simpa using hRx
  refine ⟨1 / R,by positivity,?_⟩
  intro v hv
  refine ⟨m - 1 - inner ℝ v x,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  have hpy := (real_inner_le_norm v (y - x)).trans
    (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  rw [inner_sub_right,one_div,inv_mul_eq_div] at hpy
  rcases le_total ‖y - x‖ R with h | h
  · have hmy : m ≤ F y := hm (mem_image_of_mem F hy)
    linarith only [hmy,hpy,(div_le_one hpos).mpr h]
  · have hd : 0 < ‖y - x‖ := hpos.trans_le h
    let b := R / ‖y - x‖
    have hbpos : 0 < b := div_pos hpos hd
    have ha : 0 ≤ 1 - b := sub_nonneg.mpr ((div_le_one hd).mpr h)
    have hab : 1 - b + b = 1 := sub_add_cancel _ _
    let z := (1 - b) • x + b • y
    have hz : z ∈ D := hF.1 hx hy ha hbpos.le hab
    have hdist : dist z x = R := by
      have he : z - x = b • (y - x) := by
        unfold z
        rw [sub_smul,one_smul,smul_sub]
        abel
      rw [dist_eq_norm,he,norm_smul,Real.norm_of_nonneg hbpos.le,div_mul_cancel₀ _ hd.ne']
    have hz' : F x + 1 < F z := by
      by_contra! hle
      exact hdist.not_lt (Metric.mem_ball.mp (hR ⟨hz,hle⟩))
    have hc : F z ≤ (1 - b) * F x + b * F y := hF.2 hx hy ha hbpos.le hab
    have hdiff : 1 ≤ (F y - F x) * (R / ‖y - x‖) := by
      change 1 ≤ (F y - F x) * b
      linarith only [hc,hz']
    rw [← mul_div_assoc, le_div_iff₀ hd, one_mul] at hdiff
    have hmx : m ≤ F x := hm (mem_image_of_mem F hx)
    linarith only [hmx,hpy,(div_le_iff₀ hpos).mpr hdiff]
