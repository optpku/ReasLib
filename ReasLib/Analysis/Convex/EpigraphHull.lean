module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Algebra.Ring.Real
public import ReasLib.Data.EReal.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace ReasLib.Analysis.Convex

/-- If the values of an extended-real function at `a` and `b` are at most the real height `r`,
then every point at height `r` with horizontal coordinate in `[a, b]` belongs to the convex hull
of its real-height epigraph. -/
public theorem mem_convexHull_realEpigraph_of_mem_Icc {f : ℝ → EReal} {a b x r : ℝ}
    (hx : x ∈ Set.Icc a b) (ha : f a ≤ (r : EReal)) (hb : f b ≤ (r : EReal)) :
    (x, r) ∈ convexHull ℝ (realEpigraph f) := by
  rw [← segment_eq_Icc (hx.1.trans hx.2), segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, htx⟩ := hx
  have hline : AffineMap.lineMap (a, r) (b, r) t = (x, r) := by
    apply Prod.ext
    · simpa only [AffineMap.lineMap_apply_module, Prod.fst_add, Prod.smul_def] using htx
    · simpa only [AffineMap.lineMap_apply_module, Prod.snd_add, Prod.smul_def] using
        (AffineMap.lineMap_same_apply r t)
  rw [← hline]
  exact (convex_convexHull ℝ (realEpigraph f)).lineMap_mem
    (subset_convexHull ℝ (realEpigraph f) (mem_realEpigraph.mpr ha))
    (subset_convexHull ℝ (realEpigraph f) (mem_realEpigraph.mpr hb)) ht

/-- The real function `x ↦ 1 / (1 + |x|)`. -/
@[expose] public noncomputable def invOneAddAbs (x : ℝ) : ℝ :=
  1 / (1 + |x|)

/-- The real-height epigraph of `x ↦ 1 / (1 + |x|)` in the real plane. -/
public noncomputable abbrev invOneAddAbsEpigraph : Set (ℝ × ℝ) :=
  realEpigraph fun x : ℝ ↦ (invOneAddAbs x : EReal)

/-- A point belongs to the reciprocal epigraph exactly when its height is at least
`1 / (1 + |x|)`, where `x` is its horizontal coordinate. -/
@[simp]
public theorem mem_invOneAddAbsEpigraph_iff (p : ℝ × ℝ) :
    p ∈ invOneAddAbsEpigraph ↔ 1 / (1 + |p.1|) ≤ p.2 := by
  rcases p with ⟨x, r⟩
  exact mem_realEpigraph.trans EReal.coe_le_coe_iff

/-- The real-height epigraph of `x ↦ 1 / (1 + |x|)` is closed. -/
public theorem isClosed_invOneAddAbsEpigraph :
    IsClosed invOneAddAbsEpigraph := by
  -- The defining inequality compares two continuous functions on the plane.
  have hden : Continuous fun p : ℝ × ℝ ↦ 1 + |p.1| :=
    continuous_const.add continuous_fst.abs
  have hcont : Continuous fun p : ℝ × ℝ ↦ 1 / (1 + |p.1|) :=
    continuous_const.div hden fun p ↦ ne_of_gt (show 0 < 1 + |p.1| by positivity)
  have hset : invOneAddAbsEpigraph = {p : ℝ × ℝ | 1 / (1 + |p.1|) ≤ p.2} :=
    Set.ext mem_invOneAddAbsEpigraph_iff
  rw [hset]
  exact isClosed_le hcont continuous_snd

/-- Every point of the reciprocal epigraph has strictly positive height. -/
private lemma snd_pos_of_mem_invOneAddAbsEpigraph (p : ℝ × ℝ)
    (hp : p ∈ invOneAddAbsEpigraph) : 0 < p.2 := by
  rw [mem_invOneAddAbsEpigraph_iff] at hp
  exact (one_div_pos.mpr (by positivity)).trans_le hp

/-- Every point of the open upper half-plane belongs to the convex hull of the reciprocal
epigraph. -/
private lemma mem_convexHull_invOneAddAbsEpigraph_of_mem_upperHalfPlane (p : ℝ × ℝ)
    (hp : p ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ)) :
    p ∈ convexHull ℝ invOneAddAbsEpigraph := by
  rcases p with ⟨x, r⟩
  have hr : 0 < r := (Set.mem_prod.mp hp).2
  let M : ℝ := max (|x| + 1) (1 / r)
  have hMr : 1 / r ≤ M := le_max_right (|x| + 1) (1 / r)
  have hM_pos : 0 < M := (one_div_pos.mpr hr).trans_le hMr
  have hx_abs_lt_M : |x| < M := by
    have hleft : |x| + 1 ≤ M := le_max_left (|x| + 1) (1 / r)
    linarith
  have hx : x ∈ Set.Icc (-M) M :=
    ⟨(abs_lt.mp hx_abs_lt_M).1.le, (abs_lt.mp hx_abs_lt_M).2.le⟩
  -- At both endpoints the function is below the chosen height.
  have hsmall : 1 / (1 + M) < r := by
    have hden_pos : 0 < 1 + M := by linarith
    exact (one_div_lt hden_pos hr).mpr (by linarith)
  have hM_abs : |M| = M := abs_of_nonneg hM_pos.le
  refine mem_convexHull_realEpigraph_of_mem_Icc
    (f := fun y : ℝ ↦ (invOneAddAbs y : EReal)) hx ?_ ?_
  · exact EReal.coe_le_coe_iff.mpr (by simpa [invOneAddAbs, abs_neg, hM_abs] using hsmall.le)
  · exact EReal.coe_le_coe_iff.mpr (by simpa [invOneAddAbs, hM_abs] using hsmall.le)

/-- The convex hull of the closure of the reciprocal epigraph is the open upper half-plane. -/
public theorem convexHull_closure_invOneAddAbsEpigraph :
    convexHull ℝ (closure invOneAddAbsEpigraph) = Set.univ ×ˢ Set.Ioi (0 : ℝ) := by
  rw [isClosed_invOneAddAbsEpigraph.closure_eq]
  apply le_antisymm
  · refine convexHull_min ?_ (convex_univ.prod (convex_Ioi (0 : ℝ)))
    intro p hp
    exact Set.mem_prod.mpr ⟨Set.mem_univ _, snd_pos_of_mem_invOneAddAbsEpigraph p hp⟩
  · -- At each positive height, the epigraph contains two points bracketing the given point.
    intro p hp
    exact mem_convexHull_invOneAddAbsEpigraph_of_mem_upperHalfPlane p hp

/-- The closure of the convex hull of the reciprocal epigraph is the closed upper half-plane. -/
public theorem closure_convexHull_invOneAddAbsEpigraph :
    closure (convexHull ℝ invOneAddAbsEpigraph) = Set.univ ×ˢ Set.Ici (0 : ℝ) := by
  calc
    closure (convexHull ℝ invOneAddAbsEpigraph)
        = closure (convexHull ℝ (closure invOneAddAbsEpigraph)) := by
            rw [isClosed_invOneAddAbsEpigraph.closure_eq]
    _ = closure (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
          rw [convexHull_closure_invOneAddAbsEpigraph]
    _ = Set.univ ×ˢ Set.Ici (0 : ℝ) := by
          rw [closure_prod_eq, closure_univ, closure_Ioi]

/-- For the closed epigraph of `x ↦ 1 / (1 + |x|)`, taking closure before or after the
convex hull gives different sets. -/
public theorem convexHull_closure_ne_closure_convexHull_invOneAddAbsEpigraph :
    convexHull ℝ (closure invOneAddAbsEpigraph) ≠
      closure (convexHull ℝ invOneAddAbsEpigraph) := by
  intro hEq
  -- The origin belongs to the closed upper half-plane and is excluded from the open one.
  have horigin_mem : ((0 : ℝ), (0 : ℝ)) ∈ closure (convexHull ℝ invOneAddAbsEpigraph) := by
    rw [closure_convexHull_invOneAddAbsEpigraph]
    simp
  have horigin_not_mem : ((0 : ℝ), (0 : ℝ)) ∉ convexHull ℝ (closure invOneAddAbsEpigraph) := by
    rw [convexHull_closure_invOneAddAbsEpigraph]
    simp
  exact horigin_not_mem (hEq ▸ horigin_mem)

end ReasLib.Analysis.Convex
