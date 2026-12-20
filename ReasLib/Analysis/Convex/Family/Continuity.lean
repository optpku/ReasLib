/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Guangxuan Pan, Siyuan Shao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Family
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# Joint continuity of convex families

A real-valued family that is convex in its spatial argument on a relatively open
convex set in a finite-dimensional real normed space is jointly continuous there
if it is continuous in the locally compact parameter at every point of a dense
subset of that set. The results cover open domains directly and relatively open
domains by passing to coordinates on their affine spans.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 10.
-/

public section

open Set Filter

namespace ConvexOn

variable {E : Type*} [NormedAddCommGroup E]

/-- If `C` is open and `x₀ ∈ C`, then some closed ball around `x₀` is contained in `C`. -/
private lemma exists_closedBall_subset_of_isOpen
    {C : Set E} (hCopen : IsOpen C) {x0 : E}
    (hx0 : x0 ∈ C) : ∃ r : ℝ, 0 < r ∧ Metric.closedBall x0 r ⊆ C :=
  Metric.nhds_basis_closedBall.mem_iff.mp (hCopen.mem_nhds hx0)

/-- A continuous real-valued function is bounded on a compact set (rephrased over a subtype). -/
private lemma isBounded_range_subtype_of_continuous_compact {T : Type*} [TopologicalSpace T]
    {K : Set T} (hK : IsCompact K) {g : T → ℝ} (hg : Continuous g) :
    Bornology.IsBounded (Set.range fun t : {t // t ∈ K} => g t.1) := by
  have hEq : (Set.range fun t : {t // t ∈ K} => g t.1) = g '' K := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t.1, t.2, rfl⟩
    · rintro ⟨t, htK, rfl⟩
      exact ⟨⟨t, htK⟩, rfl⟩
  have himage : IsCompact (g '' K) := hK.image hg
  simpa [hEq] using himage.isBounded

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A family of real-valued convex functions on an open convex set `C` is jointly continuous
on `C ×ˢ univ` if it depends continuously at each point of `C` on a locally compact parameter. -/
theorem continuousOn_prod_of_isOpen {T : Type*} [TopologicalSpace T]
    [LocallyCompactSpace T] {C : Set E} (hCopen : IsOpen C)
    (hCconv : Convex ℝ C) (f : E × T → Real)
    (hfconv : ∀ t, ConvexOn ℝ C (fun x => f (x, t)))
    (hfcont : ∀ x ∈ C, Continuous fun t => f (x, t)) :
    ContinuousOn f (C ×ˢ (Set.univ : Set T)) := by
  classical
  intro p hp
  rcases p with ⟨x0, t0⟩
  have hx0 : x0 ∈ C := hp.1
  -- We show continuity within `C ×ˢ univ` at the point `(x0,t0)`.
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  -- Choose a compact neighborhood `K` of `t0`.
  rcases exists_compact_mem_nhds t0 with ⟨K, hKcomp, hKnhds⟩
  -- Choose a closed ball around `x0` contained in `C`.
  rcases exists_closedBall_subset_of_isOpen (C := C) hCopen hx0 with
    ⟨r, hrpos, hballsub⟩
  let S : Set E := Metric.closedBall x0 r
  -- Index the family by the subtype of `K`.
  let I : Type _ := {t : T // t ∈ K}
  let g : I → E → ℝ := fun t x => f (x, t.1)
  have hgconv : ∀ t : I, ConvexOn ℝ C (fun x => g t x) := by
    intro t
    simpa [g] using hfconv t.1
  -- Pointwise boundedness of the family on `C` comes from continuity in `t` on the compact set `K`.
  have hgpt : Function.PointwiseBoundedOn g C := by
    intro x hx
    -- Use compactness of `K` and continuity of `t ↦ f(x,t)`.
    have : Bornology.IsBounded (Set.range fun t : I => (fun t : T => f (x, t)) t.1) :=
      isBounded_range_subtype_of_continuous_compact (T := T) (K := K) hKcomp
        (g := fun t : T => f (x, t)) (hfcont x hx)
    simpa [g] using this
  -- Obtain a common Lipschitz bound on the closed ball `S`.
  have hSclosed : IsClosed S := Metric.isClosed_closedBall
  have hSbdd : Bornology.IsBounded S := Metric.isBounded_closedBall
  have hSsub : S ⊆ C := hballsub
  have hEquiLip : Function.EquiLipschitzRelativeTo g S := by
    exact
      (ConvexOn.family_bounds_of_isOpen_of_pointwiseBoundedOn
            (I := I) (C := C) hCopen hCconv g hgconv hgpt (S := S) hSclosed hSbdd hSsub).2
  rcases hEquiLip with ⟨L, hL⟩
  have hL1pos : 0 < ((L : ℝ) + 1) := by
    have hLnonneg : 0 ≤ (L : ℝ) := by exact_mod_cast L.2
    linarith
  have hL1ne : ((L : ℝ) + 1) ≠ 0 := ne_of_gt hL1pos
  -- Control the `t`-variation at `x0` using continuity.
  have hcont_t : Filter.Tendsto (fun t : T => f (x0, t)) (nhds t0) (nhds (f (x0, t0))) :=
    (hfcont x0 hx0).tendsto t0
  have hV' : ∀ᶠ t in nhds t0, dist (f (x0, t)) (f (x0, t0)) < ε / 2 :=
    (Metric.tendsto_nhds.1 hcont_t) (ε / 2) (by linarith)
  let V : Set T := {t : T | dist (f (x0, t)) (f (x0, t0)) < ε / 2} ∩ K
  have hV : V ∈ nhds t0 := Filter.inter_mem hV' hKnhds
  -- Control the `x`-variation uniformly for `t ∈ K` using the equi-Lipschitz estimate.
  let δx : ℝ := (ε / 2) / ((L : ℝ) + 1)
  have hδxpos : 0 < δx := div_pos (by linarith) hL1pos
  let U : Set E := Metric.ball x0 (min r δx)
  have hU : U ∈ nhdsWithin x0 C :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x0 (lt_min hrpos hδxpos))
  -- Build a neighborhood in the product filter and use the triangle inequality.
  have hEq :
      nhdsWithin (x0, t0) (C ×ˢ (Set.univ : Set T)) = (nhdsWithin x0 C) ×ˢ (nhds t0) := by
    simpa [nhdsWithin_univ] using (nhdsWithin_prod_eq x0 t0 C (Set.univ : Set T))
  have hUV' : U ×ˢ V ∈ (nhdsWithin x0 C) ×ˢ (nhds t0) :=
    Filter.prod_mem_prod hU hV
  have hUV : U ×ˢ V ∈ nhdsWithin (x0, t0) (C ×ˢ (Set.univ : Set T)) := by
    simpa [hEq] using hUV'
  refine Filter.mem_of_superset hUV ?_
  rintro ⟨x, t⟩ hxt
  rcases hxt with ⟨hxU, htV⟩
  have htK : t ∈ K := htV.2
  have htcont : dist (f (x0, t)) (f (x0, t0)) < ε / 2 := htV.1
  have hxlt_min : dist x x0 < min r δx := by simpa [U, Metric.mem_ball] using hxU
  have hxlt_r : dist x x0 < r := lt_of_lt_of_le hxlt_min (min_le_left _ _)
  have hxlt_δx : dist x x0 < δx := lt_of_lt_of_le hxlt_min (min_le_right _ _)
  have hxS : x ∈ S := by
    have hxle : dist x x0 ≤ r := le_of_lt hxlt_r
    simpa [S, Metric.mem_closedBall] using hxle
  have hx0S : x0 ∈ S := by
    simpa [S] using
      (Metric.mem_closedBall_self (α := E) (x := x0) (ε := r)
        (le_of_lt hrpos))
  let i : I := ⟨t, htK⟩
  have hdist_le : dist (f (x, t)) (f (x0, t)) ≤ (L : ℝ) * dist x x0 := by
    -- `dist x x0` is symmetric, so it does not matter which order we use.
    simpa [g, dist_comm] using (hL i).dist_le_mul x hxS x0 hx0S
  have hmul_lt : ((L : ℝ) + 1) * dist x x0 < ε / 2 := by
    have hxlt_δx' : dist x x0 < δx := by simpa [dist_comm] using hxlt_δx
    have : ((L : ℝ) + 1) * dist x x0 < ((L : ℝ) + 1) * δx :=
      mul_lt_mul_of_pos_left hxlt_δx' hL1pos
    have hmul : ((L : ℝ) + 1) * δx = ε / 2 := by
      simpa [δx] using (mul_div_cancel₀ (a := ε / 2) (b := (L : ℝ) + 1) hL1ne)
    simpa [hmul] using this
  have hle_mul :
      (L : ℝ) * dist x x0 ≤ ((L : ℝ) + 1) * dist x x0 := by
    have hLle : (L : ℝ) ≤ (L : ℝ) + 1 := by linarith
    exact mul_le_mul_of_nonneg_right hLle dist_nonneg
  have hxcont : dist (f (x, t)) (f (x0, t)) < ε / 2 :=
    lt_of_le_of_lt (le_trans hdist_le hle_mul) hmul_lt
  have htri :
      dist (f (x, t)) (f (x0, t0)) ≤
        dist (f (x, t)) (f (x0, t)) + dist (f (x0, t)) (f (x0, t0)) :=
    dist_triangle (f (x, t)) (f (x0, t)) (f (x0, t0))
  have :
      dist (f (x, t)) (f (x0, t0)) < ε / 2 + ε / 2 :=
    lt_of_le_of_lt htri (add_lt_add hxcont htcont)
  simpa [add_halves] using this

/-- A family of real-valued convex functions on an open convex set `C` is jointly continuous
on `C ×ˢ univ` if it depends continuously on a locally compact parameter at each point of
a dense subset `C'` of `C`. -/
theorem continuousOn_prod_of_isOpen_of_dense {T : Type*}
    [TopologicalSpace T] [LocallyCompactSpace T] {C : Set E}
    (hCopen : IsOpen C) (hCconv : Convex ℝ C) (f : E × T → Real)
    (hfconv : ∀ t, ConvexOn ℝ C (fun x => f (x, t))) {C' : Set E}
    (hC'sub : C' ⊆ C) (hCclosure : C ⊆ closure C')
    (hfcont : ∀ x ∈ C', Continuous fun t => f (x, t)) :
    ContinuousOn f (C ×ˢ (Set.univ : Set T)) := by
  classical
  intro p hp
  rcases p with ⟨x0, t0⟩
  have hx0 : x0 ∈ C := hp.1
  -- We show continuity within `C ×ˢ univ` at the point `(x0,t0)`.
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  -- Choose a compact neighborhood `K` of `t0`.
  rcases exists_compact_mem_nhds t0 with ⟨K, hKcomp, hKnhds⟩
  have ht0K : t0 ∈ K := mem_of_mem_nhds hKnhds
  -- Choose a closed ball around `x0` contained in `C`.
  rcases exists_closedBall_subset_of_isOpen (C := C) hCopen hx0 with
    ⟨r, hrpos, hballsub⟩
  let S : Set E := Metric.closedBall x0 r
  -- Index the family by the subtype of `K`.
  let I : Type _ := {t : T // t ∈ K}
  let g : I → E → ℝ := fun t x => f (x, t.1)
  have hgconv : ∀ t : I, ConvexOn ℝ C (fun x => g t x) := by
    intro t
    simpa [g] using hfconv t.1
  -- The dense subset supplies the convex-hull inclusion.
  have hC'hull : C ⊆ convexHull ℝ (closure C') :=
    hCclosure.trans (subset_convexHull ℝ (closure C'))
  -- Pointwise upper bounds on `C'` come from continuity in `t` on the compact set `K`.
  have hC'bdAbove : ∀ x ∈ C', BddAbove (Set.range fun t : I => g t x) := by
    intro x hxC'
    have hbdd :
        Bornology.IsBounded (Set.range fun t : I => (fun t : T => f (x, t)) t.1) :=
      isBounded_range_subtype_of_continuous_compact (T := T) (K := K) hKcomp
        (g := fun t : T => f (x, t)) (hfcont x hxC')
    rcases hbdd.subset_closedBall (0 : ℝ) with ⟨R, hR⟩
    refine ⟨R, ?_⟩
    intro y hy
    have hy' : y ∈ Metric.closedBall (0 : ℝ) R := hR hy
    have hyR : |y| ≤ R := by
      simpa [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hy'
    exact (abs_le.mp hyR).2
  -- Find a single point of `C` with a common lower bound.
  have hx0C'cl : x0 ∈ closure C' := hCclosure hx0
  have hexists_bddBelow : ∃ x ∈ C, BddBelow (Set.range fun t : I => g t x) := by
    rcases (Metric.mem_closure_iff.1 hx0C'cl) 1 (by linarith) with ⟨xw, hxwC', -⟩
    have hbdd :
        Bornology.IsBounded (Set.range fun t : I => (fun t : T => f (xw, t)) t.1) :=
      isBounded_range_subtype_of_continuous_compact (T := T) (K := K) hKcomp
        (g := fun t : T => f (xw, t)) (hfcont xw hxwC')
    rcases hbdd.subset_closedBall (0 : ℝ) with ⟨R, hR⟩
    refine ⟨xw, hC'sub hxwC', ?_⟩
    refine ⟨-R, ?_⟩
    intro y hy
    have hy' : y ∈ Metric.closedBall (0 : ℝ) R := hR hy
    have hyR : |y| ≤ R := by
      simpa [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hy'
    exact (abs_le.mp hyR).1
  -- Obtain a common Lipschitz bound on the closed ball `S`.
  have hSclosed : IsClosed S := Metric.isClosed_closedBall
  have hSbdd : Bornology.IsBounded S := Metric.isBounded_closedBall
  have hSsub : S ⊆ C := hballsub
  have hEquiLip : Function.EquiLipschitzRelativeTo g S := by
    exact
      (ConvexOn.family_bounds_of_isOpen_of_bddOnSubset
            (I := I) (C := C) hCopen hCconv g hgconv (C' := C') hC'sub hC'hull
            hC'bdAbove hexists_bddBelow (S := S) hSclosed hSbdd hSsub).2
  rcases hEquiLip with ⟨L, hL⟩
  have hL1pos : 0 < ((L : ℝ) + 1) := by
    have hLnonneg : 0 ≤ (L : ℝ) := by exact_mod_cast L.2
    linarith
  have hL1ne : ((L : ℝ) + 1) ≠ 0 := ne_of_gt hL1pos
  -- Pick a nearby `x1 ∈ C' ∩ S` and use continuity in `t` at `x1`
  -- to control the `t`-variation at `x0`.
  have hε8 : 0 < ε / 8 := by linarith
  let δ1 : ℝ := min r ((ε / 8) / ((L : ℝ) + 1))
  have hδ1pos : 0 < δ1 := lt_min hrpos (div_pos hε8 hL1pos)
  rcases (Metric.mem_closure_iff.1 hx0C'cl) δ1 hδ1pos with ⟨x1, hx1C', hx1dist⟩
  have hx1dist_x0x1 : dist x0 x1 < δ1 := by simpa using hx1dist
  have hx1dist_x1x0 : dist x1 x0 < δ1 := by simpa [dist_comm] using hx1dist
  have hx1S : x1 ∈ S := by
    have hx1le : dist x1 x0 ≤ r := le_of_lt (lt_of_lt_of_le hx1dist_x1x0 (min_le_left _ _))
    simpa [S, Metric.mem_closedBall, dist_comm] using hx1le
  have hx0S : x0 ∈ S := by
    simpa [S] using
      (Metric.mem_closedBall_self (α := E) (x := x0) (ε := r)
        (le_of_lt hrpos))
  have hcont_t1 :
      Filter.Tendsto (fun t : T => f (x1, t)) (nhds t0) (nhds (f (x1, t0))) :=
    (hfcont x1 hx1C').tendsto t0
  have hV' : ∀ᶠ t in nhds t0, dist (f (x1, t)) (f (x1, t0)) < ε / 4 :=
    (Metric.tendsto_nhds.1 hcont_t1) (ε / 4) (by linarith)
  let V : Set T := {t : T | dist (f (x1, t)) (f (x1, t0)) < ε / 4} ∩ K
  have hV : V ∈ nhds t0 := Filter.inter_mem hV' hKnhds
  -- Control the `x`-variation uniformly for `t ∈ K` using the equi-Lipschitz estimate.
  let δx : ℝ := (ε / 2) / ((L : ℝ) + 1)
  have hδxpos : 0 < δx := div_pos (by linarith) hL1pos
  let U : Set E := Metric.ball x0 (min r δx)
  have hU : U ∈ nhdsWithin x0 C :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x0 (lt_min hrpos hδxpos))
  -- Build a neighborhood in the product filter.
  have hEq :
      nhdsWithin (x0, t0) (C ×ˢ (Set.univ : Set T)) = (nhdsWithin x0 C) ×ˢ (nhds t0) := by
    simpa [nhdsWithin_univ] using (nhdsWithin_prod_eq x0 t0 C (Set.univ : Set T))
  have hUV' : U ×ˢ V ∈ (nhdsWithin x0 C) ×ˢ (nhds t0) :=
    Filter.prod_mem_prod hU hV
  have hUV : U ×ˢ V ∈ nhdsWithin (x0, t0) (C ×ˢ (Set.univ : Set T)) := by
    simpa [hEq] using hUV'
  refine Filter.mem_of_superset hUV ?_
  rintro ⟨x, t⟩ hxt
  rcases hxt with ⟨hxU, htV⟩
  have htK : t ∈ K := htV.2
  have htcont1 : dist (f (x1, t)) (f (x1, t0)) < ε / 4 := htV.1
  have hxlt_min : dist x x0 < min r δx := by simpa [U, Metric.mem_ball] using hxU
  have hxlt_r : dist x x0 < r := lt_of_lt_of_le hxlt_min (min_le_left _ _)
  have hxlt_δx : dist x x0 < δx := lt_of_lt_of_le hxlt_min (min_le_right _ _)
  have hxS : x ∈ S := by
    have hxle : dist x x0 ≤ r := le_of_lt hxlt_r
    simpa [S, Metric.mem_closedBall] using hxle
  let i : I := ⟨t, htK⟩
  have hdist_le : dist (f (x, t)) (f (x0, t)) ≤ (L : ℝ) * dist x x0 := by
    -- `dist x x0` is symmetric, so it does not matter which order we use.
    simpa [g, dist_comm] using (hL i).dist_le_mul x hxS x0 hx0S
  have hmul_lt : ((L : ℝ) + 1) * dist x x0 < ε / 2 := by
    have hxlt_δx' : dist x x0 < δx := by simpa [dist_comm] using hxlt_δx
    have : ((L : ℝ) + 1) * dist x x0 < ((L : ℝ) + 1) * δx :=
      mul_lt_mul_of_pos_left hxlt_δx' hL1pos
    have hmul : ((L : ℝ) + 1) * δx = ε / 2 := by
      simpa [δx] using (mul_div_cancel₀ (a := ε / 2) (b := (L : ℝ) + 1) hL1ne)
    simpa [hmul] using this
  have hle_mul :
      (L : ℝ) * dist x x0 ≤ ((L : ℝ) + 1) * dist x x0 := by
    have hLle : (L : ℝ) ≤ (L : ℝ) + 1 := by linarith
    exact mul_le_mul_of_nonneg_right hLle dist_nonneg
  have hxcont : dist (f (x, t)) (f (x0, t)) < ε / 2 :=
    lt_of_le_of_lt (le_trans hdist_le hle_mul) hmul_lt
  have hx1lt_δ1' : dist x0 x1 < (ε / 8) / ((L : ℝ) + 1) := by
    exact lt_of_lt_of_le hx1dist_x0x1 (min_le_right _ _)
  have hmul_x1 :
      ((L : ℝ) + 1) * dist x0 x1 < ε / 8 := by
    have :
        ((L : ℝ) + 1) * dist x0 x1 <
          ((L : ℝ) + 1) * ((ε / 8) / ((L : ℝ) + 1)) :=
      mul_lt_mul_of_pos_left hx1lt_δ1' hL1pos
    have hmul :
        ((L : ℝ) + 1) * ((ε / 8) / ((L : ℝ) + 1)) = ε / 8 := by
      simp [mul_div_cancel₀, hL1ne]
    simpa [hmul] using this
  have hLx0x1 : (L : ℝ) * dist x0 x1 < ε / 8 := by
    have hle :
        (L : ℝ) * dist x0 x1 ≤ ((L : ℝ) + 1) * dist x0 x1 := by
      have hLle : (L : ℝ) ≤ (L : ℝ) + 1 := by linarith
      exact mul_le_mul_of_nonneg_right hLle dist_nonneg
    exact lt_of_le_of_lt hle hmul_x1
  have htcont0 : dist (f (x0, t)) (f (x0, t0)) < ε / 2 := by
    let i0 : I := ⟨t0, ht0K⟩
    have hdist_xt : dist (f (x0, t)) (f (x1, t)) ≤ (L : ℝ) * dist x0 x1 := by
      simpa [g] using (hL i).dist_le_mul x0 hx0S x1 hx1S
    have hdist_x0t0 :
        dist (f (x1, t0)) (f (x0, t0)) ≤ (L : ℝ) * dist x0 x1 := by
      have :
          dist (f (x0, t0)) (f (x1, t0)) ≤ (L : ℝ) * dist x0 x1 := by
        simpa [g] using (hL i0).dist_le_mul x0 hx0S x1 hx1S
      simpa [dist_comm] using this
    have htri1 :
        dist (f (x0, t)) (f (x0, t0)) ≤
          dist (f (x0, t)) (f (x1, t)) +
            dist (f (x1, t)) (f (x1, t0)) +
              dist (f (x1, t0)) (f (x0, t0)) := by
      calc
        dist (f (x0, t)) (f (x0, t0)) ≤
            dist (f (x0, t)) (f (x1, t)) + dist (f (x1, t)) (f (x0, t0)) :=
          dist_triangle (f (x0, t)) (f (x1, t)) (f (x0, t0))
        _ ≤ dist (f (x0, t)) (f (x1, t)) +
              (dist (f (x1, t)) (f (x1, t0)) + dist (f (x1, t0)) (f (x0, t0))) := by
          gcongr
          exact dist_triangle (f (x1, t)) (f (x1, t0)) (f (x0, t0))
        _ = _ := by simp [add_assoc]
    have hle' :
        dist (f (x0, t)) (f (x0, t0)) ≤
          (L : ℝ) * dist x0 x1 + ε / 4 + (L : ℝ) * dist x0 x1 := by
      refine le_trans htri1 ?_
      have hbc : dist (f (x1, t)) (f (x1, t0)) ≤ ε / 4 := le_of_lt htcont1
      have hleft :
          dist (f (x0, t)) (f (x1, t)) + dist (f (x1, t)) (f (x1, t0)) ≤
            (L : ℝ) * dist x0 x1 + ε / 4 :=
        add_le_add hdist_xt hbc
      have htotal :
          (dist (f (x0, t)) (f (x1, t)) + dist (f (x1, t)) (f (x1, t0))) +
              dist (f (x1, t0)) (f (x0, t0)) ≤
            ((L : ℝ) * dist x0 x1 + ε / 4) + (L : ℝ) * dist x0 x1 :=
        add_le_add hleft hdist_x0t0
      simpa [add_assoc] using htotal
    have hfinal :
        (L : ℝ) * dist x0 x1 + ε / 4 + (L : ℝ) * dist x0 x1 < ε / 2 := by
      linarith [hLx0x1]
    exact lt_of_le_of_lt hle' hfinal
  have htri :
      dist (f (x, t)) (f (x0, t0)) ≤
        dist (f (x, t)) (f (x0, t)) + dist (f (x0, t)) (f (x0, t0)) :=
    dist_triangle (f (x, t)) (f (x0, t)) (f (x0, t0))
  have :
      dist (f (x, t)) (f (x0, t0)) < ε / 2 + ε / 2 :=
    lt_of_le_of_lt htri (add_lt_add hxcont htcont0)
  simpa [add_halves] using this

/-- A family of real-valued convex functions on a relatively open convex set `C` is jointly continuous
on `C ×ˢ univ` if it depends continuously on a locally compact parameter at each point of
a dense subset `C'` of `C`. -/
theorem continuousOn_prod_of_intrinsicInterior_eq_of_dense {T : Type*}
    [TopologicalSpace T] [LocallyCompactSpace T] {C : Set E}
    (hCopen : intrinsicInterior ℝ C = C) (hCconv : Convex ℝ C) (f : E × T → Real)
    (hfconv : ∀ t, ConvexOn ℝ C (fun x => f (x, t))) {C' : Set E}
    (hC'sub : C' ⊆ C) (hCclosure : C ⊆ closure C')
    (hfcont : ∀ x ∈ C', Continuous fun t => f (x, t)) :
    ContinuousOn f (C ×ˢ (Set.univ : Set T)) := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  let A := affineSpan ℝ C
  let p : A := ⟨x₀, subset_affineSpan ℝ C hx₀⟩
  -- Local instance justification (proof-local temporary data): the base point inhabits the affine span, supplying the torsor instance for its isometric chart.
  haveI : Nonempty A := ⟨p⟩
  let φ := AffineIsometryEquiv.constVSub ℝ p
  let g : A.direction →ᵃ[ℝ] E := A.subtype.comp φ.symm.toAffineEquiv.toAffineMap
  have hg : Isometry g := isometry_subtype_coe.comp φ.symm.isometry
  have hgC (x : E) (hx : x ∈ C) : g (φ ⟨x, subset_affineSpan ℝ C hx⟩) = x := by
    change (↑(φ.symm (φ ⟨x, subset_affineSpan ℝ C hx⟩)) : E) = x
    simp
  have hopen : IsOpen (g ⁻¹' C) := by
    have hopenA : IsOpen ((↑) ⁻¹' C : Set A) := by
      apply subset_interior_iff_isOpen.mp
      intro q hq
      have hq' : (q : E) ∈ intrinsicInterior ℝ C := hCopen.symm ▸ hq
      obtain ⟨q', hq', heq⟩ := mem_intrinsicInterior.mp hq'
      exact (Subtype.ext heq : q' = q) ▸ hq'
    exact hopenA.preimage φ.symm.isometry.continuous
  have himage : g '' (g ⁻¹' C') = C' := by
    refine (image_preimage_subset _ _).antisymm ?_
    intro x hx
    refine ⟨φ ⟨x, subset_affineSpan ℝ C (hC'sub hx)⟩, ?_, hgC x (hC'sub hx)⟩
    change g (φ ⟨x, subset_affineSpan ℝ C (hC'sub hx)⟩) ∈ C'
    rwa [hgC x (hC'sub hx)]
  have hdense : g ⁻¹' C ⊆ closure (g ⁻¹' C') := by
    intro z hz
    have hz' := hCclosure hz
    rw [← himage, hg.isClosedEmbedding.closure_image_eq] at hz'
    obtain ⟨w, hw, heq⟩ := hz'
    exact hg.injective heq ▸ hw
  have hmodel := continuousOn_prod_of_isOpen_of_dense hopen (hCconv.affine_preimage g)
    (fun q : A.direction × T => f (g q.1, q.2)) (fun t => (hfconv t).comp_affineMap g)
    (preimage_mono hC'sub) hdense (fun z hz => hfcont (g z) hz)
  let lift : (C ×ˢ (univ : Set T)) → A.direction × T := fun q =>
    (φ ⟨q.1.1, subset_affineSpan ℝ C q.2.1⟩, q.1.2)
  have hlift : Continuous lift :=
    (φ.isometry.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).subtype_mk
        (fun q : (C ×ˢ (univ : Set T)) => subset_affineSpan ℝ C q.2.1))).prodMk
      (continuous_snd.comp continuous_subtype_val)
  rw [continuousOn_iff_continuous_domRestrict]
  have hcomp := hmodel.comp_continuous hlift (fun q => by
    refine ⟨?_, mem_univ _⟩
    change g (φ ⟨q.1.1, subset_affineSpan ℝ C q.2.1⟩) ∈ C
    rw [hgC q.1.1 q.2.1]
    exact q.2.1)
  convert hcomp using 1
  funext q
  change f q.1 = f (g (φ ⟨q.1.1, subset_affineSpan ℝ C q.2.1⟩), q.1.2)
  rw [hgC q.1.1 q.2.1]

/-- A family of real-valued convex functions on a relatively open convex set `C` is jointly continuous
on `C ×ˢ univ` if it depends continuously at each point of `C` on a locally compact parameter. -/
theorem continuousOn_prod_of_intrinsicInterior_eq {T : Type*} [TopologicalSpace T]
    [LocallyCompactSpace T] {C : Set E} (hCopen : intrinsicInterior ℝ C = C)
    (hCconv : Convex ℝ C) (f : E × T → Real)
    (hfconv : ∀ t, ConvexOn ℝ C (fun x => f (x, t)))
    (hfcont : ∀ x ∈ C, Continuous fun t => f (x, t)) :
    ContinuousOn f (C ×ˢ (Set.univ : Set T)) := by
  exact continuousOn_prod_of_intrinsicInterior_eq_of_dense hCopen hCconv f hfconv
    Subset.rfl subset_closure hfcont

end ConvexOn
