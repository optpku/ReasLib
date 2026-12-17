/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.ConeConcavity.Jensen
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Geometry of a lifted cone constraint

Here `p` selects input variables, `i` inserts the image of the nonlinear
map, and `q` supplies the remaining linear variables.
-/

public section

open Set
open scoped ContDiff

namespace ConvexAnalysis.ConeGraph

variable {A B X Y : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Q : Set X} {K : ConvexCone ℝ Y} {ξ : X → Y} {S : Set B}
  {p : A →L[ℝ] X} {i : Y →L[ℝ] B} {q : A →L[ℝ] B}

/-- The joint map `(x,z) ↦ (ξ(x),z)` expressed using continuous linear maps. -/
@[expose] def graph (p : A →L[ℝ] X) (i : Y →L[ℝ] B) (q : A →L[ℝ] B) (ξ : X → Y) : A → B :=
  (i ∘ (ξ ∘ p)) + q

@[simp] theorem graph_apply (x : A) : graph p i q ξ x = i (ξ (p x)) + q x := rfl

theorem smooth (hξ : IsThreeTimesContDiffConcaveOnWith Q K ξ) :
    ContDiffOn ℝ 3 (graph p i q ξ) (p ⁻¹' interior Q) :=
  (i.contDiff.comp_contDiffOn
    (hξ.contDiffOn.comp p.contDiff.contDiffOn (mapsTo_preimage p _))).add q.contDiff.contDiffOn

/-- Terms of order at least two come only from the nonlinear coordinates. -/
theorem higher (hξ : IsThreeTimesContDiffConcaveOnWith Q K ξ)
    {x : A} (hx : p x ∈ interior Q) (h : A) {n : ℕ} (hn : n ≠ 0)
    (hle : ((n + 1 : ℕ) : ℕ∞ω) ≤ 3) :
    iteratedFDeriv ℝ (n+1) (graph p i q ξ) x (fun _ => h) =
      i (iteratedFDeriv ℝ (n+1) ξ (p x) (fun _ => p h)) := by
  have hlin : iteratedFDeriv ℝ (n+1) q x (fun _ => h) = 0 := by
    rw [iteratedFDeriv_succ_apply_right]
    simp only [q.fderiv, iteratedFDeriv_const_of_ne hn]
    simp
  have hd := hξ.contDiffOn
  have ho := (isOpen_interior (s := Q)).preimage p.continuous
  have hxo : x ∈ p ⁻¹' interior Q := hx
  have hc := hd.comp p.contDiff.contDiffOn (mapsTo_preimage p _)
  have hc' := hc.contDiffAt (ho.mem_nhds hxo)
  have ht := hd.contDiffAt (isOpen_interior.mem_nhds hx)
  unfold graph
  rw [iteratedFDeriv_add_apply ((i.contDiff.contDiffAt.comp x hc').of_le hle)
    q.contDiff.contDiffAt, add_apply, hlin, add_zero,
    i.iteratedFDeriv_comp_left hc' hle]
  have hr := p.iteratedFDerivWithin_comp_right hd isOpen_interior.uniqueDiffOn
    ho.uniqueDiffOn hx hle
  rw [iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn (hc'.of_le hle) hxo,
    iteratedFDerivWithin_eq_iteratedFDeriv isOpen_interior.uniqueDiffOn (ht.of_le hle) hx] at hr
  rw [hr]
  rfl

omit [NormedSpace ℝ B] in
/-- Translation by a recession vector preserves the interior. -/
theorem translate {v y : B} (hr : ∀ z ∈ S, z + v ∈ S) (hy : y ∈ interior S) :
    y + v ∈ interior S := by
  have h := (isOpen_interior (s := S)).preimage (continuous_id.sub (continuous_const (y := v)))
  apply mem_interior_iff_mem_nhds.mpr
  have hm : y + v ∈ (fun z => z - v) ⁻¹' interior S := by simpa using hy
  filter_upwards [h.mem_nhds hm] with z hz
  have hz' : z - v ∈ interior S := hz
  simpa using hr _ (interior_subset hz')

theorem combo (hξ : IsThreeTimesContDiffConcaveOnWith Q K ξ) (hS : Convex ℝ S)
    (hr : ∀ s ∈ K, ∀ y ∈ S, y + i s ∈ S)
    {x y : A} (hx : p x ∈ interior Q) (hy : p y ∈ interior Q)
    (hx' : graph p i q ξ x ∈ interior S) (hy' : graph p i q ξ y ∈ S)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    graph p i q ξ (a • x + b • y) ∈ interior S := by
  have hdef := hξ.jensen hx hy ha.le hb hab
  have h := translate (hr _ hdef) (hS.combo_interior_self_mem_interior hx' hy' ha hb hab)
  convert h using 1
  simp only [graph_apply, map_add, map_smul, map_sub]
  module

/-- Strict graph feasibility is convex. -/
theorem convex (hξ : IsThreeTimesContDiffConcaveOnWith Q K ξ) (hS : Convex ℝ S)
    (hr : ∀ s ∈ K, ∀ y ∈ S, y + i s ∈ S) :
    Convex ℝ ((p ⁻¹' interior Q) ∩ (graph p i q ξ ⁻¹' interior S)) := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb hab
  rcases ha.eq_or_lt with ha|ha
  · subst a
    simp only [zero_add] at hab
    subst b
    simpa using (show y ∈ ((p ⁻¹' interior Q) ∩ (graph p i q ξ ⁻¹' interior S)) from ⟨hy,hy'⟩)
  exact ⟨by rw [mem_preimage, map_add, map_smul, map_smul]
            exact hξ.convex_domain.interior hx hy ha.le hb hab,
    combo hξ hS hr hx hy hx' (interior_subset hy') ha hb hab⟩


/-- Smoothness is needed only over the open input domain. -/
theorem isOpen (hξ : IsThreeTimesContDiffConcaveOnWith Q K ξ) :
    IsOpen ((p ⁻¹' interior Q) ∩ (graph p i q ξ ⁻¹' interior S)) := by
  have ho := (isOpen_interior (s := Q)).preimage p.continuous
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,hy⟩
  have hc := (smooth (p := p) (i := i) (q := q) hξ).continuousOn.continuousAt
    (ho.mem_nhds hx)
  exact Filter.inter_mem (ho.mem_nhds hx) (hc.preimage_mem_nhds (isOpen_interior.mem_nhds hy))

/-- One strictly feasible point suffices for all interior feasible points.
Extend the segment slightly past the point under consideration. Only the
open part of the input domain is used, so no continuity on its boundary is needed. -/
theorem mapsTo_interior (hξ : IsThreeTimesContDiffConcaveOnWith Q K ξ) (hS : Convex ℝ S)
    (hr : ∀ s ∈ K, ∀ y ∈ S, y + i s ∈ S)
    {D : Set A} (ho : IsOpen D) (hp : Set.MapsTo p D (interior Q))
    (hg : Set.MapsTo (graph p i q ξ) D S)
    (hstrict : ∃ u : A, p u ∈ interior Q ∧ graph p i q ξ u ∈ interior S) :
    Set.MapsTo (graph p i q ξ) D (interior S) := by
  obtain ⟨u, hu, hu'⟩ := hstrict
  intro x hx
  have hl : Continuous (fun t : ℝ => x + t • (x-u)) := by fun_prop
  have hzero : (0 : ℝ) ∈ (fun t : ℝ => x + t • (x-u)) ⁻¹' D := by simpa using hx
  obtain ⟨r,hr₀,hr'⟩ := Metric.mem_nhds_iff.mp ((ho.preimage hl).mem_nhds hzero)
  let t := r/2
  have ht : 0 < t := half_pos hr₀
  have hy : x + t • (x-u) ∈ D := by
    apply hr'
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact half_lt_self hr₀
  have hsum : t/(1+t) + 1/(1+t) = 1 := by
    rw [← add_div, add_comm t, div_self (by positivity)]
  have h := combo hξ hS hr hu (hp hy) hu' (hg hy)
    (by positivity : 0 < t/(1+t)) (by positivity) hsum
  have he : (t/(1+t)) • u + (1/(1+t)) • (x + t • (x-u)) = x := by
    rw [div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_comm t, mul_smul, ← smul_add]
    rw [show t • u + (x + t • (x-u)) = (1+t) • x by module,
      inv_smul_smul₀ (by positivity)]
  rwa [he] at h

end ConvexAnalysis.ConeGraph
