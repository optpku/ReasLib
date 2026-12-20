/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Shu Miao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Homogenization.Euclidean
public import ReasLib.Analysis.Convex.RecessionCone.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.Convex.Cone.Closure
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Recession directions in homogenization

For a nonempty closed convex set in Euclidean space, the closure of its
height-one cone adds exactly the points at height zero whose tails are
recession directions. The recession cone is closed and consists of limits
of points of the base set scaled by antitone coefficients tending to zero.

For a convex base set, closing the base leaves the closure of the
height-one cone unchanged. The tails of the points at height one in that
closed cone recover the closure of the base.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Sections 8 and 9.
-/

public section

open EuclideanSpace Filter
open scoped Pointwise Topology

variable {n : ℕ}

private lemma continuous_headCoord :
    Continuous (headCoord (n := n)) :=
  (continuous_apply 0).comp (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin (1 + n))).continuous

private lemma continuous_tailCoords :
    Continuous (tailCoords (n := n)) :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)).symm.continuous.comp
    (continuous_pi fun i =>
      (continuous_apply (Fin.natAdd 1 i)).comp
        (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin (1 + n))).continuous)

/-- A point in the closure of the height-one cone over a closed convex set already
belongs to the cone if its first coordinate is positive. -/
lemma mem_K_of_mem_closure_K_first_pos
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCclosed : IsClosed C) (hCconv : Convex ℝ C) :
    ∀ v : EuclideanSpace ℝ (Fin (1 + n)),
      v ∈ closure (heightOneCone C : Set _) → 0 < headCoord v →
      v ∈ (heightOneCone C : Set _) := by
  intro v hv hpos
  have hmem : ∀ w, w ∈ (heightOneCone C : Set _) ↔
      0 < headCoord w ∧ tailCoords w ∈ headCoord w • C :=
    mem_K_iff_first_tail n C hCconv
  rcases mem_closure_iff_seq_limit.mp hv with ⟨u, hu, hulim⟩
  have hnormalize : ∀ k, (headCoord (u k))⁻¹ • tailCoords (u k) ∈ C := by
    intro k
    obtain ⟨hk, ⟨x, hx, heq⟩⟩ := (hmem (u k)).mp (hu k)
    change headCoord (u k) • x = tailCoords (u k) at heq
    rw [← heq, smul_smul, inv_mul_cancel₀ (ne_of_gt hk), one_smul]
    exact hx
  have hhead := (continuous_headCoord.tendsto v).comp hulim
  have htail := (continuous_tailCoords.tendsto v).comp hulim
  have hlim := ((tendsto_inv₀ (x := headCoord v) (ne_of_gt hpos)).comp hhead).smul htail
  have hx := hCclosed.mem_of_tendsto hlim (Eventually.of_forall hnormalize)
  exact (hmem v).mpr ⟨hpos, (headCoord v)⁻¹ • tailCoords v, hx, by
    simp only [smul_smul, mul_inv_cancel₀ (ne_of_gt hpos), one_smul]⟩

/-- A point at height zero in the closure of the height-one cone over a closed
convex set has tail in the recession cone of that set. -/
lemma tail_mem_recessionCone_of_mem_closure_K_first_zero
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCclosed : IsClosed C) (hCconv : Convex ℝ C) :
    ∀ v, v ∈ closure (heightOneCone C : Set _) → headCoord v = 0 →
      tailCoords v ∈ Set.rayRecessionCone ℝ C := by
  intro v hv hzero
  rcases mem_closure_iff_seq_limit.mp hv with ⟨u, hu, hulim⟩
  have hmem : ∀ w, w ∈ (heightOneCone C : Set _) ↔
      0 < headCoord w ∧ tailCoords w ∈ headCoord w • C :=
    mem_K_iff_first_tail n C hCconv
  have hscaled : ∀ k, ∃ x ∈ C, headCoord (u k) • x = tailCoords (u k) :=
    fun k => ((hmem (u k)).mp (hu k)).2
  choose x hx heq using hscaled
  apply mem_recessionCone_of_tendsto_zero_smul hCclosed hCconv hx
  · exact Eventually.of_forall fun k => ((hmem (u k)).mp (hu k)).1.le
  · simpa only [Function.comp_def, hzero] using (continuous_headCoord.tendsto v).comp hulim
  · simpa only [Function.comp_def, heq] using (continuous_tailCoords.tendsto v).comp hulim

/-- The closure of the height-one cone over a nonempty closed convex set consists of
the cone itself together with its base set's recession directions at height zero. -/
lemma closure_cone_eq_union_recession
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCne : C.Nonempty) (hCclosed : IsClosed C)
    (hCconv : Convex ℝ C) :
    closure (heightOneCone C : Set _) =
      (heightOneCone C : Set _) ∪ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ C} := by
  have hmem : ∀ w, w ∈ (heightOneCone C : Set _) ↔
      0 < headCoord w ∧ tailCoords w ∈ headCoord w • C :=
    mem_K_iff_first_tail n C hCconv
  apply Set.Subset.antisymm
  · intro v hv
    have hnonneg : 0 ≤ headCoord v :=
      (closure_minimal (t := headCoord ⁻¹' Set.Ici 0)
        (fun w hw => ((hmem w).mp hw).1.le) (isClosed_Ici.preimage continuous_headCoord)) hv
    rcases hnonneg.eq_or_lt with hzero | hpos
    · exact Or.inr ⟨hzero.symm,
        tail_mem_recessionCone_of_mem_closure_K_first_zero hCclosed hCconv v hv hzero.symm⟩
    · exact Or.inl (mem_K_of_mem_closure_K_first_pos hCclosed hCconv v hv hpos)
  · rintro v (hv | ⟨hzero, hy⟩)
    · exact subset_closure hv
    rcases recessionCone_subset_seq_limits hCne hy with ⟨x, r, hx, hanti, hr, hscaled⟩
    rcases hCne with ⟨x₀, hx₀⟩
    -- Add positive height over x₀ so that zero coefficients are allowed in the sequence.
    let s : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    let a : ℕ → ℝ := fun k => r k + s k
    let z : ℕ → EuclideanSpace ℝ (Fin n) := fun k => r k • x k + s k • x₀
    have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hspos (k : ℕ) : 0 < s k :=
      one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one)
    have hrnonneg := hanti.le_of_tendsto hr
    have hapos (k : ℕ) : 0 < a k := add_pos_of_nonneg_of_pos (hrnonneg k) (hspos k)
    have ha : Tendsto a atTop (𝓝 0) := by
      simpa only [add_zero] using hr.add hs
    have hz : Tendsto z atTop (𝓝 (tailCoords v)) := by
      simpa only [zero_smul, add_zero] using hscaled.add (hs.smul tendsto_const_nhds)
    have hzmem (k : ℕ) : z k ∈ a k • C := by
      have han : a k ≠ 0 := (hapos k).ne'
      have hsum : r k / a k + s k / a k = 1 := by
        rw [← add_div]
        exact div_self han
      refine ⟨_, hCconv (hx k) hx₀ (div_nonneg (hrnonneg k) (hapos k).le)
        (div_nonneg (hspos k).le (hapos k).le) hsum, ?_⟩
      simp only [smul_add, smul_smul, mul_div_cancel₀ _ han, z]
    let head : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t => (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 1)).symm (fun _ => t)
    let append := EuclideanSpace.appendHomeomorph 1 n
    have hcoords (t : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
        headCoord (append (head t, w)) = t ∧ tailCoords (append (head t, w)) = w := by
      have hp : headCoord (append (head t, w)) =
          (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 1) (head t)) 0 ∧
          tailCoords (append (head t, w)) = w := first_tail_append n (head t) w
      exact ⟨hp.1.trans (by simp [head]), hp.2⟩
    have hhead : Continuous head :=
      (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 1)).symm.continuous.comp
        (continuous_pi fun _ => continuous_id)
    have hvlim : append (head 0, tailCoords v) = v :=
      eq_of_headCoord_tailCoords_eq n _ _ ((hcoords 0 _).1.trans hzero.symm) (hcoords 0 _).2
    refine mem_closure_iff_seq_limit.mpr ⟨fun k => append (head (a k), z k), ?_, ?_⟩
    · intro k
      apply (hmem _).mpr
      rw [(hcoords (a k) (z k)).1, (hcoords (a k) (z k)).2]
      exact ⟨hapos k, hzmem k⟩
    · simpa only [Function.comp_def, hvlim] using
        (append.continuous.tendsto _).comp (((hhead.tendsto 0).comp ha).prodMk_nhds hz)

/-- For a nonempty closed convex set `C` in Euclidean space, the recession cone is closed
and consists of the limits of points of `C` scaled by antitone coefficients tending to zero.
The closure of the convex cone generated by `{(1, x) | x ∈ C}` adds exactly the recession
directions at height zero. -/
theorem recessionCone_closed_and_limits_and_closure_cone {n : Nat}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCne : C.Nonempty) (hCclosed : IsClosed C)
    (hCconv : Convex ℝ C) :
    IsClosed (Set.rayRecessionCone ℝ C) ∧
      Set.rayRecessionCone ℝ C =
        {y : EuclideanSpace ℝ (Fin n) |
          ∃ (x : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℕ → ℝ),
            (∀ n, x n ∈ C) ∧ Antitone r ∧ Filter.Tendsto r Filter.atTop (𝓝 (0 : ℝ)) ∧
              Filter.Tendsto (fun n => r n • x n) Filter.atTop (𝓝 y)} ∧
      closure (heightOneCone C : Set _) =
        (heightOneCone C : Set _) ∪
          {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ C} := by
  have hclosed : IsClosed (Set.rayRecessionCone ℝ C) :=
    recessionCone_isClosed_of_closed (C := C) hCclosed
  refine ⟨hclosed, ?_, ?_⟩
  · classical
    ext y
    constructor
    · intro hy
      exact recessionCone_subset_seq_limits (C := C) hCne hy
    · intro hy
      exact
        seq_limits_subset_recessionCone (C := C) hCne hCclosed hCconv hy
  · exact closure_cone_eq_union_recession hCne hCclosed hCconv

namespace EuclideanSpace

/-- Points in the closure of the height-one cone over a nonempty closed convex set
have nonnegative first coordinate. -/
lemma headCoord_nonneg_of_mem_closure_heightOneCone
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCne : C.Nonempty) (hCclosed : IsClosed C)
    (hCconv : Convex ℝ C) (v : EuclideanSpace ℝ (Fin (1 + n)))
    (hv : v ∈ closure (heightOneCone C : Set _)) : 0 ≤ headCoord v := by
  rw [closure_cone_eq_union_recession hCne hCclosed hCconv] at hv
  rcases hv with hv | hv
  · exact ((mem_K_iff_first_tail n C hCconv v).mp hv).1.le
  · exact hv.1.symm.le

/-- Closing the base set of a height-one cone leaves the closure of the cone unchanged. -/
lemma closure_heightOneCone_closure (C0 : Set (EuclideanSpace ℝ (Fin n))) :
    closure (heightOneCone C0 : Set (EuclideanSpace ℝ (Fin (1 + n)))) =
      closure (heightOneCone (closure C0) : Set (EuclideanSpace ℝ (Fin (1 + n)))) := by
  apply subset_antisymm
  · apply closure_mono
    exact ConvexCone.hull_min fun _ hv => ConvexCone.subset_hull ⟨hv.1, subset_closure hv.2⟩
  · have hcont : Continuous (liftHeightOne (n := n)) := by
      unfold liftHeightOne
      exact (appendAffineEquiv 1 n).continuous_of_finiteDimensional.comp
        (continuous_const.prodMk continuous_id)
    have himage : liftHeightOne '' C0 ⊆ (heightOneCone C0 : Set _) := by
      rintro _ ⟨x, hx, rfl⟩
      exact ConvexCone.subset_hull
        ⟨headCoord_liftHeightOne x, by simpa only [tailCoords_liftHeightOne] using hx⟩
    have hslice : {v | headCoord v = 1 ∧ tailCoords v ∈ closure C0} ⊆
        (heightOneCone C0).closure := by
      intro v hv
      rw [ConvexCone.coe_closure]
      apply closure_mono himage
      apply image_closure_subset_closure_image hcont
      exact ⟨tailCoords v, hv.2, eq_of_headCoord_tailCoords_eq n _ _
        ((headCoord_liftHeightOne _).trans hv.1.symm) (tailCoords_liftHeightOne _)⟩
    have hcone : heightOneCone (closure C0) ≤ (heightOneCone C0).closure :=
      ConvexCone.hull_min hslice
    have hsubset : (heightOneCone (closure C0) : Set (EuclideanSpace ℝ (Fin (1 + n)))) ⊆
        closure (heightOneCone C0 : Set _) := by
      rw [← ConvexCone.coe_closure]
      exact hcone
    simpa only [closure_closure] using closure_mono hsubset

/-- The tails of points at height one in the closure of the height-one cone over
a convex set form the closure of the base set. -/
lemma closure_eq_tail_slice_one_closure_heightOneCone
    {C0 : Set (EuclideanSpace ℝ (Fin n))} (hC0conv : Convex ℝ C0) :
    closure C0 =
      {x | ∃ v, v ∈ closure (heightOneCone C0 : Set _) ∧ headCoord v = 1 ∧ tailCoords v = x} := by
  rw [closure_heightOneCone_closure C0]
  ext x
  constructor
  · intro hx
    exact ⟨liftHeightOne x, subset_closure (ConvexCone.subset_hull
      ⟨headCoord_liftHeightOne x, by simpa only [tailCoords_liftHeightOne] using hx⟩),
      headCoord_liftHeightOne x, tailCoords_liftHeightOne x⟩
  · rintro ⟨v, hv, hhead, htail⟩
    have hpos : 0 < headCoord v := by simp [hhead]
    have hcone := mem_K_of_mem_closure_K_first_pos isClosed_closure hC0conv.closure v hv hpos
    have hmem : tailCoords v ∈ headCoord v • closure C0 :=
      ((mem_K_iff_first_tail n (closure C0) hC0conv.closure v).mp hcone).2
    simpa only [hhead, htail, one_smul] using hmem

end EuclideanSpace
