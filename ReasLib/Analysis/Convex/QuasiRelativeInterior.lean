/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.RelativeInterior.Comparison
import Mathlib.Analysis.Convex.Cone.Closure
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Quasirelative interiors of convex sets

The segment from a quasirelative interior point to a point of the convex set
stays in the quasirelative interior up to the far endpoint. In a separable
real Hilbert space, a nonempty closed convex set has nonempty quasirelative
interior, and that interior is dense in the set.

Continuous linear maps send quasirelative interior points to quasirelative
interior points of the image. For a convex set with nonempty quasirelative
interior in a real Hilbert space and a finite-dimensional Hilbert target,
the image of the quasirelative interior equals the relative interior of the image.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces* (2017), Chapter 6.
-/

public section

open Set Topology Filter
open scoped Pointwise

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {C : Set E}

omit [NormedSpace ℝ E] in
private theorem mem_sub_singleton_iff_translate {x z : E} :
    z ∈ C - ({x} : Set E) ↔ z + x ∈ C := by
  constructor
  · rintro ⟨y, hy, w, hw, rfl⟩
    rcases Set.mem_singleton_iff.mp hw with rfl
    simpa using hy
  · intro hz
    exact Set.mem_sub.mpr ⟨z + x, hz, x, by simp, add_sub_cancel_right z x⟩

private theorem span_translate_le {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    Submodule.span ℝ (C - ({x} : Set E)) ≤ Submodule.span ℝ (C - ({y} : Set E)) := by
  refine Submodule.span_le.mpr fun z hz ↦ ?_
  have hzy : z + x - y ∈ C - ({y} : Set E) :=
    Set.mem_sub.mpr ⟨z + x, mem_sub_singleton_iff_translate.mp hz, y, by simp, rfl⟩
  have hxy : x - y ∈ C - ({y} : Set E) := Set.mem_sub.mpr ⟨x, hx, y, by simp, rfl⟩
  have he : z + x - y - (x - y) = z := by abel
  rw [← he]
  exact Submodule.sub_mem _ (Submodule.subset_span hzy) (Submodule.subset_span hxy)

private theorem closure_hull_eq_closedSpan {S : Set E} (h0 : (0 : E) ∈ S)
    (hneg : ∀ z ∈ S, -z ∈ closure (cone S)) :
    closure (cone S) = ((Submodule.span ℝ S).topologicalClosure : Set E) := by
  let K := ConvexCone.hull ℝ S
  let V : Submodule ℝ E :=
    { carrier := {z | z ∈ K.closure ∧ -z ∈ K.closure}
      zero_mem' := by
        have hz : (0 : E) ∈ K.closure := subset_closure (ConvexCone.subset_hull h0)
        exact ⟨hz, by simpa using hz⟩
      add_mem' := by
        intro x y hx hy
        exact ⟨K.closure.add_mem hx.1 hy.1, by
          rw [neg_add_rev]
          exact K.closure.add_mem hy.2 hx.2⟩
      smul_mem' := by
        intro r x hx
        rcases lt_trichotomy r 0 with hr | rfl | hr
        · exact ⟨by simpa using K.closure.smul_mem (neg_pos.mpr hr) hx.2,
            by simpa using K.closure.smul_mem (neg_pos.mpr hr) hx.1⟩
        · have hz : (0 : E) ∈ K.closure := subset_closure (ConvexCone.subset_hull h0)
          simpa using hz
        · exact ⟨K.closure.smul_mem hr hx.1, by
            rw [← smul_neg]
            exact K.closure.smul_mem hr hx.2⟩ }
  apply Set.Subset.antisymm
  · exact closure_mono (ConvexCone.hull_min (C := (Submodule.span ℝ S).toConvexCone)
      fun z hz ↦ Submodule.subset_span hz)
  · apply closure_minimal _ isClosed_closure
    have hs : Submodule.span ℝ S ≤ V :=
      Submodule.span_le.mpr fun z hz ↦ ⟨subset_closure (ConvexCone.subset_hull hz), hneg z hz⟩
    exact fun z hz ↦ (hs hz).1

/-- If `x` belongs to the quasirelative interior of a convex set and `y` belongs to the set,
the segment from `x` to `y` stays in the quasirelative interior for parameters in `[0, 1)`. -/
theorem Convex.lineMap_mem_quasiRelativeInterior (hC : Convex ℝ C)
    {x y : E} (hx : x ∈ qri C) (hy : y ∈ C) {t : ℝ} (ht : t ∈ Ico 0 1) :
    AffineMap.lineMap x y t ∈ qri C := by
  obtain ⟨hxC, hxK⟩ := Set.mem_quasiRelativeInterior_iff.mp hx
  let p := AffineMap.lineMap x y t
  have hp : p ∈ C := hC.segment_subset hxC hy
    (lineMap_mem_segment ℝ x y ⟨ht.1, ht.2.le⟩)
  have hspan := le_antisymm (span_translate_le hxC hp) (span_translate_le hp hxC)
  have hK : cone (C - ({x} : Set E)) ⊆ cone (C - ({p} : Set E)) := by
    apply ConvexCone.hull_min
    intro z hz
    let q := AffineMap.lineMap (z + x) y t
    have hq : q ∈ C := hC.segment_subset (mem_sub_singleton_iff_translate.mp hz) hy
      (lineMap_mem_segment ℝ _ _ ⟨ht.1, ht.2.le⟩)
    have hqp : q - p = (1 - t) • z := by
      dsimp [q, p]
      simp only [AffineMap.lineMap_apply_module]
      module
    have hm := ConvexCone.subset_hull (R := ℝ)
      (Set.mem_sub.mpr ⟨q, hq, p, by simp, hqp⟩ :
        (1 - t) • z ∈ C - ({p} : Set E))
    have ht' := sub_pos.mpr ht.2
    have hs := (ConvexCone.hull ℝ (C - ({p} : Set E))).smul_mem (inv_pos.mpr ht') hm
    rwa [smul_smul, inv_mul_cancel₀ ht'.ne', one_smul] at hs
  refine Set.mem_quasiRelativeInterior_iff.mpr ⟨hp, Set.Subset.antisymm ?_ ?_⟩
  · exact closure_mono (ConvexCone.hull_min (C := (Submodule.span ℝ _).toConvexCone)
      fun _ hz ↦ Submodule.subset_span hz)
  · rw [← hspan, ← hxK]
    exact closure_mono hK

/-- A continuous linear map sends quasirelative interior points of a set to
quasirelative interior points of its image. -/
theorem ContinuousLinearMap.image_quasiRelativeInterior_subset (L : E →L[ℝ] F) :
    L '' qri C ⊆ qri (L '' C) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hxC, hxK⟩ := Set.mem_quasiRelativeInterior_iff.mp hx
  have hxI : L x ∈ L '' C := mem_image_of_mem L hxC
  refine Set.mem_quasiRelativeInterior_iff.mpr ⟨hxI, closure_hull_eq_closedSpan ?_ ?_⟩
  · exact Set.mem_sub.mpr ⟨L x, hxI, L x, by simp, sub_self _⟩
  · rintro z ⟨_, ⟨y, hy, rfl⟩, u, hu, rfl⟩
    rcases Set.mem_singleton_iff.mp hu with rfl
    have hyx : y - x ∈ C - ({x} : Set E) :=
      Set.mem_sub.mpr ⟨y, hy, x, by simp, rfl⟩
    have hneg : -(y - x) ∈ closure (cone (C - ({x} : Set E))) := by
      rw [hxK]
      exact Submodule.le_topologicalClosure _ (Submodule.neg_mem _ (Submodule.subset_span hyx))
    have hmap : ∀ w ∈ cone (C - ({x} : Set E)), L w ∈ cone (L '' C - ({L x} : Set F)) := by
      apply ConvexCone.hull_min (C := ConvexCone.comap L.toLinearMap (ConvexCone.hull ℝ (L '' C - ({L x} : Set F))))
      intro w hw
      change L w ∈ cone (L '' C - ({L x} : Set F))
      have hwC : w + x ∈ C := mem_sub_singleton_iff_translate.mp hw
      exact ConvexCone.subset_hull (Set.mem_sub.mpr
        ⟨L (w + x), mem_image_of_mem L hwC, L x, by simp, by simp [map_add]⟩)
    simpa only [map_neg, map_sub] using map_mem_closure L.continuous hneg hmap

end

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [hComplete : CompleteSpace H] {C : Set H}

omit hComplete in
private theorem normalized_tsum_smul_mem (hC : Convex ℝ C) (hclosed : IsClosed C)
    {p : H} (hp : p ∈ C) {z : ℕ → H} (hz : ∀ n, z n ∈ C) {w : ℕ → ℝ}
    (hw : ∀ n, 0 ≤ w n) (hws : Summable w) (hzs : Summable fun n ↦ w n • z n)
    (hpos : 0 < ∑' n, w n) :
    (∑' n, w n)⁻¹ • (∑' n, w n • z n) ∈ C := by
  let T := ∑' n, w n
  let mass (n : ℕ) := T⁻¹ * ∑ i ∈ Finset.range n, w i
  have hmass : Tendsto mass atTop (𝓝 1) := by
    simpa [mass, T, inv_mul_cancel₀ hpos.ne'] using
      (tendsto_const_nhds (x := T⁻¹)).mul hws.hasSum.tendsto_sum_nat
  have hsum := (tendsto_const_nhds (x := T⁻¹)).smul hzs.hasSum.tendsto_sum_nat
  have hlim := hsum.add ((tendsto_const_nhds (x := (1 : ℝ))).sub hmass |>.smul
    (tendsto_const_nhds (x := p)))
  simp only [sub_self, zero_smul, add_zero] at hlim
  apply hclosed.mem_of_tendsto hlim
  filter_upwards with n
  let I := (Finset.range n).map Function.Embedding.some
  let a : Option ℕ → ℝ := fun i ↦ i.elim (1 - mass n) (fun j ↦ T⁻¹ * w j)
  let f : Option ℕ → H := fun i ↦ i.elim p z
  have hm : mass n ≤ 1 := by
    calc
      mass n ≤ T⁻¹ * T := mul_le_mul_of_nonneg_left
        (hws.sum_le_tsum _ (fun i _ ↦ hw i)) (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hnone : none ∉ I := by simp [I]
  have ha : ∀ i ∈ insert none I, 0 ≤ a i := by
    intro i _
    cases i with
    | none => exact sub_nonneg.mpr hm
    | some i => exact mul_nonneg (inv_nonneg.mpr hpos.le) (hw i)
  have ht : ∑ i ∈ insert none I, a i = 1 := by
    rw [Finset.sum_insert hnone]
    simp [I, a, mass, Finset.mul_sum]
  have hf : ∀ i ∈ insert none I, f i ∈ C := by
    intro i _
    cases i with
    | none => exact hp
    | some i => exact hz i
  have hmem := hC.sum_mem ha ht hf
  rw [Finset.sum_insert hnone] at hmem
  simpa [I, a, f, Finset.smul_sum, smul_smul, add_comm] using hmem

private theorem exists_quasiRelativeInterior_point [TopologicalSpace.SeparableSpace H]
    (hC : Convex ℝ C) (hclosed : IsClosed C) (hne : C.Nonempty) : (qri C).Nonempty := by
  obtain ⟨p, hp⟩ := hne
  let d : ℕ → C := @TopologicalSpace.denseSeq C _ _ ⟨⟨p, hp⟩⟩
  have hd : DenseRange d := @TopologicalSpace.denseRange_denseSeq C _ _ ⟨⟨p, hp⟩⟩
  let z : ℕ → H := fun n ↦ d n
  let g : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  let w : ℕ → ℝ := fun n ↦ g n / (1 + ‖z n‖)
  have hg : Summable g := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hw (n : ℕ) : 0 < w n := by dsimp [w, g]; positivity
  have hwle (n : ℕ) : w n ≤ g n := by
    rw [show w n = g n / (1 + ‖z n‖) by rfl, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (z n), (show 0 ≤ g n by dsimp [g]; positivity)]
  have hnorm (n : ℕ) : ‖w n • z n‖ ≤ g n := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hw n)]
    dsimp [w]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [show 0 ≤ g n by dsimp [g]; positivity]
  have hws : Summable w := hg.of_nonneg_of_le (fun n ↦ (hw n).le) hwle
  have hzs : Summable (fun n ↦ w n • z n) := hg.of_norm_bounded hnorm
  let T := ∑' n, w n
  have hT : 0 < T := hws.tsum_pos (fun n ↦ (hw n).le) 0 (hw 0)
  let x := T⁻¹ • (∑' n, w n • z n)
  have hx : x ∈ C :=
    normalized_tsum_smul_mem hC hclosed hp (fun n ↦ (d n).property)
      (fun n ↦ (hw n).le) hws hzs hT
  refine ⟨x, Set.mem_quasiRelativeInterior_iff.mpr ⟨hx, closure_hull_eq_closedSpan ?_ ?_⟩⟩
  · exact Set.mem_sub.mpr ⟨x, hx, x, by simp, sub_self x⟩
  · have hpoints : ∀ n, -(z n - x) ∈ cone (C - ({x} : Set H)) := by
      intro n
      let v : ℕ → ℝ := fun i ↦ if i = n then 0 else w i
      have hv (i : ℕ) : 0 ≤ v i := by dsimp [v]; split <;> positivity
      have hvs : Summable v :=
        hg.of_nonneg_of_le hv (fun i ↦ by
          by_cases hi : i = n
          · simp [v, hi, g]
          · simpa [v, hi] using hwle i)
      have hys : Summable fun i ↦ v i • z i :=
        hg.of_norm_bounded (fun i ↦ by
          by_cases hi : i = n
          · simp [v, hi, g]
          · simpa [v, hi] using hnorm i)
      let U := ∑' i, v i
      have hU : 0 < U :=
        hvs.tsum_pos hv (n + 1) (by simpa [v, Nat.succ_ne_self] using hw (n + 1))
      let y := U⁻¹ • (∑' i, v i • z i)
      have hy : y ∈ C :=
        normalized_tsum_smul_mem hC hclosed hp (fun i ↦ (d i).property) hv hvs hys hU
      have hmass : T = w n + U := hws.tsum_eq_add_tsum_ite n
      have hsum : (∑' i, w i • z i) = w n • z n + ∑' i, v i • z i := by
        rw [hzs.tsum_eq_add_tsum_ite n]
        congr 1
        apply tsum_congr
        intro i
        by_cases hi : i = n <;> simp [v, hi]
      have hxsum : T • x = w n • z n + U • y := by
        dsimp only [x, y]
        rw [smul_smul, mul_inv_cancel₀ hT.ne', one_smul,
          smul_smul, mul_inv_cancel₀ hU.ne', one_smul, hsum]
      have hbal : w n • (-(z n - x)) = U • (y - x) := by
        rw [hmass, add_smul] at hxsum
        calc
          w n • (-(z n - x)) = (w n • x + U • x) - w n • z n - U • x := by
            simp only [smul_neg, smul_sub]
            abel
          _ = U • (y - x) := by rw [hxsum, add_sub_cancel_left, smul_sub]
      have hdiff : y - x ∈ cone (C - ({x} : Set H)) :=
        ConvexCone.subset_hull (Set.mem_sub.mpr ⟨y, hy, x, by simp, rfl⟩)
      let K := ConvexCone.hull ℝ (C - ({x} : Set H))
      have hh := K.smul_mem (inv_pos.mpr (hw n)) (K.smul_mem hU hdiff)
      rwa [← hbal, smul_smul, inv_mul_cancel₀ (hw n).ne', one_smul] at hh
    rintro _ ⟨y, hy, u, hu, rfl⟩
    rcases Set.mem_singleton_iff.mp hu with rfl
    have hm : (⟨y, hy⟩ : C) ∈ closure (Set.range d) := hd _
    have hc : Continuous (fun a : C ↦ -((a : H) - x)) :=
      (continuous_subtype_val.sub continuous_const).neg
    exact map_mem_closure (f := fun a : C ↦ -((a : H) - x)) hc hm
      (by rintro _ ⟨i, rfl⟩; exact hpoints i)

/-- A closed convex set in a separable real Hilbert space is the closure of its
quasirelative interior. -/
theorem Convex.closed_eq_closure_quasiRelativeInterior [TopologicalSpace.SeparableSpace H]
    {C : Set H} (hclosed : IsClosed C) (hC : Convex ℝ C) : C = closure (qri C) := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · have he : qri (∅ : Set H) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun x hx ↦ (Set.mem_quasiRelativeInterior_iff.mp hx).1)
    rw [he, closure_empty]
  · obtain ⟨x, hx⟩ := exists_quasiRelativeInterior_point hC hclosed hne
    refine Set.Subset.antisymm ?_ (closure_minimal
      (fun _ hy ↦ (Set.mem_quasiRelativeInterior_iff.mp hy).1) hclosed)
    intro y hy
    apply closure_mono (s := openSegment ℝ x y) ?_ (segment_subset_closure_openSegment
      (right_mem_segment ℝ x y))
    rw [openSegment_eq_image_lineMap]
    rintro _ ⟨t, ht, rfl⟩
    exact hC.lineMap_mem_quasiRelativeInterior hx hy ⟨ht.1.le, ht.2⟩

/-- A nonempty closed convex set in a separable real Hilbert space has nonempty
quasirelative interior. -/
theorem Convex.quasiRelativeInterior_nonempty [TopologicalSpace.SeparableSpace H]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (hC : Convex ℝ C) : (qri C).Nonempty := by
  by_contra h
  exact hne.ne_empty (by simpa [Set.not_nonempty_iff_eq_empty.mp h] using
    Convex.closed_eq_closure_quasiRelativeInterior hclosed hC)

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [hCompleteK : CompleteSpace K] [FiniteDimensional ℝ K]

include hComplete hCompleteK

/-- If a convex set in a real Hilbert space has nonempty quasirelative interior, the
relative interior of its image in a finite-dimensional real Hilbert space is the image
of its quasirelative interior. -/
theorem ContinuousLinearMap.relativeInterior_image {C : Set H} (L : H →L[ℝ] K) (hC : Convex ℝ C)
    (hne : (qri C).Nonempty) : ri (L '' C) = L '' qri C := by
  have hI : Convex ℝ (L '' C) := hC.linear_image L.toLinearMap
  refine Set.Subset.antisymm ?_ ?_
  · intro y hy
    obtain ⟨x, hx⟩ := hne
    have hxI : L x ∈ L '' C := ⟨x, (Set.mem_quasiRelativeInterior_iff.mp hx).1, rfl⟩
    rw [hI.relativeInterior_eq_intrinsicInterior] at hy
    obtain ⟨t, ht, htmem⟩ := exists_lineMap_mem_of_mem_intrinsicInterior hy hxI
    obtain ⟨z, hz, he⟩ := htmem
    have ht0 : 0 < t := by linarith
    refine ⟨AffineMap.lineMap x z t⁻¹,
      hC.lineMap_mem_quasiRelativeInterior hx hz ⟨(inv_pos.mpr ht0).le, inv_lt_one_of_one_lt₀ ht⟩,
      ?_⟩
    rw [AffineMap.lineMap_apply_module', map_add, map_smul, map_sub, he, AffineMap.lineMap_apply_module']
    rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul, sub_add_cancel]
  · rw [hI.relativeInterior_eq_quasiRelativeInterior]
    exact L.image_quasiRelativeInterior_subset

end
