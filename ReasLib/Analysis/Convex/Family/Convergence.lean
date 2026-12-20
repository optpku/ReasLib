/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Guangxuan Pan, Siyuan Shao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Family
public import ReasLib.Analysis.Convex.PointwiseLimit
import ReasLib.Topology.Sequences
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

/-!
# Convergence of sequences of convex functions

For real-valued convex functions on a relatively open convex domain in a
finite-dimensional space, pointwise convergence on a dense subset gives a
convex limit on the whole domain and uniform convergence on each closed bounded
subset. Pointwise boundedness on a dense subset gives a subsequence with the
same convergence properties. A pointwise extended-real limsup bound by a
real-valued convex function also gives an eventual uniform upper bound by that
function plus any positive tolerance on each closed bounded subset.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 10.
-/

public section

open Set Filter

namespace ConvexOn

variable {E : Type*} [NormedAddCommGroup E]

/-- If `x ∈ interior S'` and `x ∈ closure C'`, then for every `δ > 0` there exists a point
`z ∈ C' ∩ S'` within distance `δ` of `x`. -/
private lemma exists_nearby_mem_inter_of_mem_interior_of_mem_closure
    {C' S' : Set E} {x : E}
    (hxS' : x ∈ interior S') (hxC' : x ∈ closure C') :
    ∀ δ : ℝ, 0 < δ → ∃ z, z ∈ C' ∧ z ∈ S' ∧ dist z x < δ := by
  intro δ hδ
  have hnhds : S' ∈ nhds x := mem_interior_iff_mem_nhds.1 hxS'
  rcases Metric.mem_nhds_iff.1 hnhds with ⟨r, hrpos, hrsub⟩
  have hminpos : 0 < min δ r := lt_min hδ hrpos
  rcases (Metric.mem_closure_iff.1 hxC') (min δ r) hminpos with ⟨z, hzC', hzx⟩
  have hzx' : dist z x < min δ r := by simpa [dist_comm] using hzx
  have hzS' : z ∈ S' := by
    apply hrsub
    simpa [Metric.mem_ball, dist_comm] using (lt_of_lt_of_le hzx' (min_le_right _ _))
  refine ⟨z, hzC', hzS', ?_⟩
  exact lt_of_lt_of_le hzx' (min_le_left _ _)

/-- A compact set admits a finite `δ`-net with points in `C' ∩ S'`, provided `C'` is dense
around points of `S` and `S` sits inside `interior S'`. -/
private lemma exists_finset_net_in_inter
    {C' S S' : Set E} (hScomp : IsCompact S)
    (hSint : S ⊆ interior S') (hSclosure : S ⊆ closure C') :
    ∀ δ : ℝ, 0 < δ →
      ∃ t : Finset E,
        (∀ z ∈ t, z ∈ C' ∧ z ∈ S') ∧ ∀ x ∈ S, ∃ z ∈ t, dist x z < δ := by
  classical
  intro δ hδ
  let r : ℝ := δ / 2
  have hrpos : 0 < r := by
    simpa [r] using (half_pos hδ)
  -- First, cover `S` by finitely many balls of radius `r` centered at points of `S`.
  rcases hScomp.elim_nhds_subcover (U := fun x => Metric.ball x r)
      (hU := by
        intro x hx
        exact Metric.ball_mem_nhds x hrpos) with ⟨t0, ht0S, hcover0⟩
  -- For each chosen center `x0 ∈ t0`, pick `z0 ∈ C' ∩ S'` within distance `r` of `x0`.
  have hzExists :
      ∀ x0 : {x // x ∈ t0}, ∃ z, z ∈ C' ∧ z ∈ S' ∧ dist x0.1 z < r := by
    intro x0
    have hx0S : x0.1 ∈ S := ht0S x0.1 x0.2
    have hx0Int : x0.1 ∈ interior S' := hSint hx0S
    have hx0Cl : x0.1 ∈ closure C' := hSclosure hx0S
    rcases
        exists_nearby_mem_inter_of_mem_interior_of_mem_closure
          (C' := C') (S' := S') (x := x0.1) hx0Int hx0Cl r hrpos with
      ⟨z, hzC', hzS', hzx⟩
    refine ⟨z, hzC', hzS', ?_⟩
    simpa [dist_comm] using hzx
  classical
  choose zOf hzOfC hzOfS hzOfdist using hzExists
  let t : Finset E := (t0.attach).image fun x0 => zOf x0
  refine ⟨t, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_image.1 hz with ⟨x0, hx0, rfl⟩
    exact ⟨hzOfC x0, hzOfS x0⟩
  · intro x hxS
    have hxcover : x ∈ ⋃ x0 ∈ t0, Metric.ball x0 r := hcover0 hxS
    rcases (by simpa using hxcover) with ⟨x0, hx0t0, hxball⟩
    let x0' : {x // x ∈ t0} := ⟨x0, hx0t0⟩
    refine ⟨zOf x0', ?_, ?_⟩
    · -- Membership in `t`.
      have : x0' ∈ t0.attach := by simp [x0']
      exact (Finset.mem_image.2 ⟨x0', this, rfl⟩)
    · -- Distance estimate.
      have hxx0 : dist x x0 < r := by
        simpa [Metric.mem_ball] using hxball
      have hx0z : dist x0 (zOf x0') < r := hzOfdist x0'
      have htri : dist x (zOf x0') ≤ dist x x0 + dist x0 (zOf x0') :=
        dist_triangle x x0 (zOf x0')
      have hlt : dist x (zOf x0') < r + r :=
        lt_of_le_of_lt htri (add_lt_add hxx0 hx0z)
      have : r + r = δ := by
        simp [r, add_halves]
      simpa [this] using hlt

omit [NormedAddCommGroup E] in
/-- A finite family of convergent real sequences is uniformly Cauchy on the index set. -/
private lemma exists_tail_cauchy_on_finset
    {f : ℕ → E → Real} (t : Finset E)
    (hpoint :
      ∀ z ∈ t, ∃ l : Real, Filter.Tendsto (fun i => f i z) Filter.atTop (nhds l)) :
    ∀ ε : Real, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ∀ z ∈ t, ‖f i z - f j z‖ < ε := by
  classical
  revert hpoint
  refine Finset.induction_on t ?base ?step
  · intro hpoint ε hε
    refine ⟨0, ?_⟩
    intro i hi j hj z hz
    simp at hz
  · intro a0 t ha0_notMem htIH hpoint ε hε
    have hpoint_t :
        ∀ z ∈ t, ∃ l : Real, Filter.Tendsto (fun i => f i z) Filter.atTop (nhds l) := by
      intro z hz
      exact hpoint z (by simp [hz])
    rcases htIH hpoint_t ε hε with ⟨N₁, hN₁⟩
    rcases hpoint a0 (by simp [ha0_notMem]) with ⟨l, hl⟩
    have ha0Cauchy : CauchySeq fun i => f i a0 := hl.cauchySeq
    rcases (Metric.cauchySeq_iff.1 ha0Cauchy) ε hε with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, ?_⟩
    intro i hi j hj w hw
    rcases Finset.mem_insert.1 hw with hw0 | hw'
    · have hi' : N₂ ≤ i := le_of_max_le_right hi
      have hj' : N₂ ≤ j := le_of_max_le_right hj
      subst hw0
      have : dist (f i w) (f j w) < ε := hN₂ i hi' j hj'
      simpa [dist_eq_norm, norm_sub_rev] using this
    · have hi' : N₁ ≤ i := le_of_max_le_left hi
      have hj' : N₁ ≤ j := le_of_max_le_left hj
      exact hN₁ i hi' j hj' w hw'

/-- Triangle inequality estimate upgrading control on a finite `δ`-net to control on all of `S`
under an equi-Lipschitz hypothesis. -/
private lemma uniformCauchyOn_of_equiLipschitz_and_finset_net
    {f : ℕ → E → Real} {S S' : Set E}
    {t : Finset E} {L : NNReal} (hL : ∀ i, LipschitzOnWith L (f i) S')
    (hSsub : S ⊆ S') (htsub : ∀ z ∈ t, z ∈ S') {ε δ : Real}
    (hδbound : (((L : Real) + 1) * δ) ≤ ε / 3) {N : ℕ}
    (hfin : ∀ i ≥ N, ∀ j ≥ N, ∀ z ∈ t, dist (f i z) (f j z) < ε / 3)
    (hcover : ∀ x ∈ S, ∃ z ∈ t, dist x z < δ) :
    ∀ i ≥ N, ∀ j ≥ N, ∀ x ∈ S, dist (f i x) (f j x) < ε := by
  classical
  intro i hi j hj x hx
  rcases hcover x hx with ⟨z, hzT, hxzlt⟩
  have hxS' : x ∈ S' := hSsub hx
  have hzS' : z ∈ S' := htsub z hzT
  have hL1pos : 0 < ((L : Real) + 1) := by
    have hLnonneg : 0 ≤ (L : Real) := by exact_mod_cast L.2
    linarith
  have hixz : dist (f i x) (f i z) < ε / 3 := by
    have hle : dist (f i x) (f i z) ≤ (L : Real) * dist x z :=
      (hL i).dist_le_mul x hxS' z hzS'
    have hle' : dist (f i x) (f i z) ≤ ((L : Real) + 1) * dist x z := by
      have hLle : (L : Real) ≤ (L : Real) + 1 := by linarith
      exact le_trans hle (mul_le_mul_of_nonneg_right hLle dist_nonneg)
    have hlt'' : ((L : Real) + 1) * dist x z < ((L : Real) + 1) * δ :=
      mul_lt_mul_of_pos_left hxzlt hL1pos
    have hlt' : ((L : Real) + 1) * dist x z < ε / 3 :=
      lt_of_lt_of_le hlt'' hδbound
    exact lt_of_le_of_lt hle' hlt'
  have hjzx : dist (f j z) (f j x) < ε / 3 := by
    have hle : dist (f j z) (f j x) ≤ (L : Real) * dist z x :=
      (hL j).dist_le_mul z hzS' x hxS'
    have hle' : dist (f j z) (f j x) ≤ ((L : Real) + 1) * dist z x := by
      have hLle : (L : Real) ≤ (L : Real) + 1 := by linarith
      exact le_trans hle (mul_le_mul_of_nonneg_right hLle dist_nonneg)
    have hlt'' : ((L : Real) + 1) * dist z x < ((L : Real) + 1) * δ := by
      simpa [dist_comm] using mul_lt_mul_of_pos_left hxzlt hL1pos
    have hlt' : ((L : Real) + 1) * dist z x < ε / 3 :=
      lt_of_lt_of_le hlt'' hδbound
    exact lt_of_le_of_lt hle' hlt'
  have hizjz : dist (f i z) (f j z) < ε / 3 := hfin i hi j hj z hzT
  have htri : dist (f i x) (f j x) ≤
      dist (f i x) (f i z) + dist (f i z) (f j z) + dist (f j z) (f j x) :=
    dist_triangle4 (f i x) (f i z) (f j z) (f j x)
  have hlt : dist (f i x) (f j x) < ε / 3 + ε / 3 + ε / 3 :=
    lt_of_le_of_lt htri (add_lt_add (add_lt_add hixz hizjz) hjzx)
  have hsum : ε / 3 + ε / 3 + ε / 3 = ε := by nlinarith
  simpa [hsum] using hlt

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- If a sequence of real-valued convex functions on an open convex set `C` converges
pointwise on a dense subset `C'` of `C`, then it converges pointwise on `C` to a convex
function and uniformly on every closed bounded subset of `C`. -/
theorem exists_limit_of_isOpen_of_tendstoOn_dense
    {C : Set E} (hCopen : IsOpen C) (hCconv : Convex ℝ C)
    (f : ℕ → E → Real) (hfconv : ∀ i, ConvexOn ℝ C (f i))
    {C' : Set E} (hC'sub : C' ⊆ C) (hCclosure : C ⊆ closure C')
    (hpoint :
      ∀ x ∈ C', ∃ l : Real, Filter.Tendsto (fun i => f i x) Filter.atTop (nhds l)) :
    ∃ f_lim : E → Real,
      (∀ x ∈ C, Filter.Tendsto (fun i => f i x) Filter.atTop (nhds (f_lim x))) ∧
        ConvexOn ℝ C f_lim ∧
          ∀ S : Set E,
            IsClosed S → Bornology.IsBounded S → S ⊆ C →
              ∀ ε : Real, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ x ∈ S, ‖f i x - f_lim x‖ < ε := by
  classical
  by_cases hCempty : C = ∅
  · refine ⟨fun _ => 0, ?_, ?_, ?_⟩
    · intro x hx
      simp [hCempty] at hx
    · subst hCempty
      refine ⟨convex_empty, ?_⟩
      intro x hx
      exact hx.elim
    · intro S hSclosed hSbdd hSsub ε hε
      have hSem : S = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro x hx
        have : False := by
          simpa [hCempty] using (hSsub hx)
        exact this.elim
      subst hSem
      refine ⟨0, ?_⟩
      intro i hi x hx
      simpa using hx.elim
  have hCne : C.Nonempty := Set.nonempty_iff_ne_empty.2 hCempty
  have hC'hull : C ⊆ convexHull ℝ (closure C') :=
    hCclosure.trans (subset_convexHull ℝ (closure C'))
  have hC'bdAbove : ∀ x ∈ C', BddAbove (Set.range fun i : ℕ => f i x) := by
    intro x hx
    rcases hpoint x hx with ⟨l, hl⟩
    exact hl.bddAbove_range
  have hC'ne : C'.Nonempty := by
    by_contra hC'ne'
    have hC'empty : C' = (∅ : Set E) := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro x hx
      exact hC'ne' ⟨x, hx⟩
    rcases hCne with ⟨x, hxC⟩
    have : False := by
      have hxcl : x ∈ closure C' := hCclosure hxC
      simp [hC'empty] at hxcl
    exact this.elim
  have hexists_bddBelow : ∃ x ∈ C, BddBelow (Set.range fun i : ℕ => f i x) := by
    rcases hC'ne with ⟨x0, hx0C'⟩
    have hx0C : x0 ∈ C := hC'sub hx0C'
    rcases hpoint x0 hx0C' with ⟨l, hl⟩
    exact ⟨x0, hx0C, hl.bddBelow_range⟩

  -- Uniform Cauchy property on any closed bounded subset of `C`.
  have hCauchyOn :
      ∀ S : Set E,
        IsClosed S → Bornology.IsBounded S → S ⊆ C →
          ∀ ε : Real, 0 < ε →
            ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ∀ x ∈ S, ‖f i x - f j x‖ < ε := by
    intro S hSclosed hSbdd hSsub ε hε
    have hScomp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hSclosed hSbdd
    rcases (hScomp.exists_cthickening_subset_open hCopen hSsub) with ⟨δ0, hδ0pos, hS'thick_subC⟩
    let S' : Set E := Metric.cthickening δ0 S
    have hSsubsetS' : S ⊆ S' := by
      simpa [S'] using (Metric.self_subset_cthickening (δ := δ0) (E := S))
    have hSint : S ⊆ interior S' := by
      have : S ⊆ Metric.thickening δ0 S :=
        Metric.self_subset_thickening hδ0pos S
      have : S ⊆ interior S' := by
        refine this.trans ?_
        simpa [S'] using (Metric.thickening_subset_interior_cthickening δ0 S)
      exact this
    have hSclosure : S ⊆ closure C' := hSsub.trans hCclosure
    have hS'closed : IsClosed S' := by
      simpa [S'] using (Metric.isClosed_cthickening (δ := δ0) (E := S))
    have hS'bdd : Bornology.IsBounded S' := by
      simpa [S'] using hSbdd.cthickening
    have hS'subC : S' ⊆ C := by
      simpa [S'] using hS'thick_subC
    have hEquiLip : Function.EquiLipschitzRelativeTo f S' := by
      exact
        (ConvexOn.family_bounds_of_isOpen_of_bddOnSubset
              (I := ℕ) (C := C) hCopen hCconv f hfconv (C' := C') hC'sub hC'hull
              hC'bdAbove hexists_bddBelow (S := S') hS'closed hS'bdd hS'subC).2
    rcases hEquiLip with ⟨L, hL⟩
    have hL1pos : 0 < ((L : Real) + 1) := by
      have hLnonneg : 0 ≤ (L : Real) := by exact_mod_cast L.2
      linarith
    have hL1ne : ((L : Real) + 1) ≠ 0 := ne_of_gt hL1pos
    let δ : Real := (ε / 3) / ((L : Real) + 1)
    have hδpos : 0 < δ := by
      have : 0 < ε / 3 := by nlinarith
      exact div_pos this hL1pos
    have hδbound : ((L : Real) + 1) * δ ≤ ε / 3 := by
      have : ((L : Real) + 1) * δ = ε / 3 := by
        simpa [δ] using (mul_div_cancel₀ (a := ε / 3) (b := (L : Real) + 1) hL1ne)
      exact le_of_eq this
    rcases
        exists_finset_net_in_inter (C' := C') (S := S) (S' := S')
          hScomp hSint hSclosure δ hδpos with
      ⟨t, htmem, htcover⟩
    have hpoint_t :
        ∀ z ∈ t, ∃ l : Real, Filter.Tendsto (fun i => f i z) Filter.atTop (nhds l) := by
      intro z hz
      have hzC' : z ∈ C' := (htmem z hz).1
      exact hpoint z hzC'
    rcases
        exists_tail_cauchy_on_finset (f := f) t hpoint_t
          (ε / 3) (by nlinarith) with
      ⟨N, hN⟩
    have htS' : ∀ z ∈ t, z ∈ S' := by
      intro z hz
      exact (htmem z hz).2
    have hfin :
        ∀ i ≥ N, ∀ j ≥ N, ∀ z ∈ t, dist (f i z) (f j z) < ε / 3 := by
      intro i hi j hj z hz
      have : ‖f i z - f j z‖ < ε / 3 := hN i hi j hj z hz
      simpa [dist_eq_norm] using this
    refine ⟨N, ?_⟩
    intro i hi j hj x hxS
    have hdist :
        dist (f i x) (f j x) < ε :=
      uniformCauchyOn_of_equiLipschitz_and_finset_net (f := f) (S := S)
        (S' := S') (t := t) (L := L) hL hSsubsetS' htS' hδbound hfin htcover i hi j hj x
        hxS
    simpa [dist_eq_norm] using hdist

  -- Define the pointwise limit function by choosing the limit at each `x ∈ C`.
  have hlim_exists :
      ∀ x ∈ C, ∃ l : Real, Filter.Tendsto (fun i => f i x) Filter.atTop (nhds l) := by
    intro x hxC
    have hxCauchy : CauchySeq fun i => f i x := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      rcases Metric.nhds_basis_closedBall.mem_iff.mp (hCopen.mem_nhds hxC) with
        ⟨r, hrpos, hballsub⟩
      have hSclosed : IsClosed (Metric.closedBall x r) := Metric.isClosed_closedBall
      have hSbdd : Bornology.IsBounded (Metric.closedBall x r) := Metric.isBounded_closedBall
      have hSsub : Metric.closedBall x r ⊆ C := hballsub
      rcases hCauchyOn (S := Metric.closedBall x r) hSclosed hSbdd hSsub ε hε with ⟨N, hN⟩
      refine ⟨N, ?_⟩
      intro i hi j hj
      have hxmem : x ∈ Metric.closedBall x r := by
        simpa using
          (Metric.mem_closedBall_self (x := x) (ε := r) (le_of_lt hrpos))
      have : ‖f i x - f j x‖ < ε := hN i hi j hj x hxmem
      simpa [dist_eq_norm] using this
    exact cauchySeq_tendsto_of_complete hxCauchy
  let fLimC : {x // x ∈ C} → Real := fun x => Classical.choose (hlim_exists x.1 x.2)
  have hfLimC :
      ∀ x : {x // x ∈ C},
        Filter.Tendsto (fun i => f i x.1) Filter.atTop (nhds (fLimC x)) := fun x =>
    Classical.choose_spec (hlim_exists x.1 x.2)
  let f_lim : E → Real := fun x =>
    if hx : x ∈ C then fLimC ⟨x, hx⟩ else 0
  have hf_lim_tendsto :
      ∀ x ∈ C, Filter.Tendsto (fun i => f i x) Filter.atTop (nhds (f_lim x)) := by
    intro x hxC
    simpa [f_lim, hxC] using (hfLimC ⟨x, hxC⟩)
  have hf_lim_conv : ConvexOn ℝ C f_lim :=
    of_pointwise_tendsto (C := C) hCconv
      (f := f) (g := f_lim) hf_lim_tendsto hfconv
  refine ⟨f_lim, hf_lim_tendsto, hf_lim_conv, ?_⟩
  intro S hSclosed hSbdd hSsub ε hε
  have hε2 : 0 < ε / 2 := by nlinarith
  rcases hCauchyOn (S := S) hSclosed hSbdd hSsub (ε / 2) hε2 with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro i hi x hxS
  have hxC : x ∈ C := hSsub hxS
  have ht : Filter.Tendsto (fun j => f j x) Filter.atTop (nhds (f_lim x)) := hf_lim_tendsto x hxC
  have hEv :
      ∀ᶠ j in Filter.atTop, ‖f i x - f j x‖ < ε / 2 := by
    refine (Filter.eventually_atTop.2 ?_)
    refine ⟨N, ?_⟩
    intro j hj
    exact hN i hi j hj x hxS
  have hEv' :
      ∀ᶠ j in Filter.atTop, f j x ∈ Metric.closedBall (f i x) (ε / 2) := by
    filter_upwards [hEv] with j hj
    have : dist (f j x) (f i x) ≤ ε / 2 := by
      have : dist (f i x) (f j x) < ε / 2 := by simpa [dist_eq_norm] using hj
      simpa [dist_comm] using (le_of_lt this)
    simpa [Metric.mem_closedBall] using this
  have hmem : f_lim x ∈ Metric.closedBall (f i x) (ε / 2) :=
    (Metric.isClosed_closedBall).mem_of_tendsto ht hEv'
  have hdist : dist (f i x) (f_lim x) ≤ ε / 2 := by
    have : dist (f_lim x) (f i x) ≤ ε / 2 := by
      simpa [Metric.mem_closedBall] using hmem
    simpa [dist_comm] using this
  have hlt : dist (f i x) (f_lim x) < ε := lt_of_le_of_lt hdist (by nlinarith)
  simpa [dist_eq_norm] using hlt

/-- If a sequence of real-valued convex functions on a relatively open convex set `C` converges
pointwise on a dense subset `C'` of `C`, then it converges pointwise on `C` to a convex
function and uniformly on every closed bounded subset of `C`. -/
theorem exists_limit_of_intrinsicInterior_eq_of_tendstoOn_dense
    {C : Set E} (hCopen : intrinsicInterior ℝ C = C) (hCconv : Convex ℝ C)
    (f : ℕ → E → Real) (hfconv : ∀ i, ConvexOn ℝ C (f i))
    {C' : Set E} (hC'sub : C' ⊆ C) (hCclosure : C ⊆ closure C')
    (hpoint :
      ∀ x ∈ C', ∃ l : Real, Filter.Tendsto (fun i => f i x) Filter.atTop (nhds l)) :
    ∃ f_lim : E → Real,
      (∀ x ∈ C, Filter.Tendsto (fun i => f i x) Filter.atTop (nhds (f_lim x))) ∧
        ConvexOn ℝ C f_lim ∧
          ∀ S : Set E,
            IsClosed S → Bornology.IsBounded S → S ⊆ C →
              ∀ ε : Real, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ x ∈ S, ‖f i x - f_lim x‖ < ε := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨fun _ => 0, by simp, convexOn_const _ convex_empty, ?_⟩
    intro S _ _ hS ε hε
    refine ⟨0, fun i hi x hx => ?_⟩
    exact (hS hx).elim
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
  obtain ⟨l, hlim, _, hunif⟩ := exists_limit_of_isOpen_of_tendstoOn_dense hopen
    (hCconv.affine_preimage g) (fun i z => f i (g z)) (fun i => (hfconv i).comp_affineMap g)
    (preimage_mono hC'sub) hdense (fun z hz => hpoint (g z) hz)
  let f_lim : E → ℝ := l ∘ Function.invFun g
  have hlim_eq (z : A.direction) : f_lim (g z) = l z :=
    congrArg l (Function.leftInverse_invFun hg.injective z)
  have hpoint_lim : ∀ x ∈ C, Filter.Tendsto (fun i => f i x) Filter.atTop (nhds (f_lim x)) := by
    intro x hx
    let z := φ ⟨x, subset_affineSpan ℝ C hx⟩
    have hgz : g z = x := hgC x hx
    have hz : z ∈ g ⁻¹' C := by change g z ∈ C; rwa [hgz]
    rw [← hgz, hlim_eq]
    exact hlim z hz
  refine ⟨f_lim, hpoint_lim, of_pointwise_tendsto hCconv hpoint_lim hfconv, ?_⟩
  intro S hSclosed hSbdd hSsub ε hε
  obtain ⟨N, hN⟩ := hunif (g ⁻¹' S) (hSclosed.preimage hg.continuous)
    (hg.antilipschitzWith.isBounded_preimage hSbdd) (preimage_mono hSsub) ε hε
  refine ⟨N, fun i hi x hx => ?_⟩
  let z := φ ⟨x, subset_affineSpan ℝ C (hSsub hx)⟩
  have hgz : g z = x := hgC x (hSsub hx)
  have hz : z ∈ g ⁻¹' S := by change g z ∈ S; rwa [hgz]
  rw [← hgz, hlim_eq]
  exact hN i hi z hz

/-- If `limsup (u i) ≤ a`, then `max (u i) a` tends to `a`. -/
private lemma tendsto_max_of_limsup_le {u : ℕ → Real} {a : Real}
    (h : Filter.limsup (fun i : ℕ => (u i : EReal)) Filter.atTop ≤ (a : EReal)) :
    Filter.Tendsto (fun i => max (u i) a) Filter.atTop (nhds a) := by
  -- Use the `ε`-definition of convergence in a metric space.
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ha_lt : (a : EReal) < ((a + ε : Real) : EReal) := by
    exact EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right a hε)
  have hEvE :
      ∀ᶠ i in Filter.atTop, (u i : EReal) < ((a + ε : Real) : EReal) :=
    (Filter.limsup_le_iff).1 h _ ha_lt
  have hEv : ∀ᶠ i in Filter.atTop, u i < a + ε := by
    filter_upwards [hEvE] with i hi
    exact EReal.coe_lt_coe_iff.1 hi
  filter_upwards [hEv] with i hi
  have hmaxlt : max (u i) a < a + ε :=
    max_lt_iff.2 ⟨hi, lt_add_of_pos_right a hε⟩
  have hsub : max (u i) a - a < ε := by linarith
  have hnonneg : 0 ≤ max (u i) a - a := sub_nonneg.2 (le_max_right _ _)
  have habs : |max (u i) a - a| < ε := by
    simpa [abs_of_nonneg hnonneg] using hsub
  simpa [Real.dist_eq] using habs

/-- If `g` is uniformly within `ε` of `f` on `S`, and `f ≤ g`, then `g ≤ f + ε` on `S`. -/
private lemma le_add_of_uniform_norm_sub_lt_of_le {X : Type*}
    {g : ℕ → X → Real} {f : X → Real} {S : Set X} {ε : Real} {N : ℕ}
    (hU : ∀ i ≥ N, ∀ x ∈ S, ‖g i x - f x‖ < ε) (hle : ∀ i x, f x ≤ g i x) :
    ∀ i ≥ N, ∀ x ∈ S, g i x ≤ f x + ε := by
  intro i hi x hxS
  have hnorm : ‖g i x - f x‖ < ε := hU i hi x hxS
  have hnonneg : 0 ≤ g i x - f x := sub_nonneg.2 (hle i x)
  have habs : |g i x - f x| < ε := by
    simpa [Real.norm_eq_abs] using hnorm
  have hsub : g i x - f x < ε := by
    simpa [abs_of_nonneg hnonneg] using habs
  have : g i x < f x + ε := by linarith
  exact le_of_lt this

/-- If the pointwise extended-real limsup of a sequence of convex functions on a relatively open convex
set `C` is bounded above by a real-valued convex function `f`, then eventually the sequence
is bounded above by `f + ε` uniformly on each closed bounded subset of `C` for each `ε > 0`. -/
theorem eventually_le_add_of_intrinsicInterior_eq_of_limsup_le
    {C : Set E} (hCopen : intrinsicInterior ℝ C = C) (hCconv : Convex ℝ C)
    {f : E → Real} (hfconv : ConvexOn ℝ C f)
    (fseq : ℕ → E → Real) (hfseqconv : ∀ i, ConvexOn ℝ C (fseq i))
    (hlimsup :
      ∀ x ∈ C, Filter.limsup (fun i : ℕ => (fseq i x : EReal)) Filter.atTop ≤ (f x : EReal)) :
    ∀ S : Set E,
      IsClosed S → Bornology.IsBounded S → S ⊆ C →
        ∀ ε : Real, 0 < ε → ∃ i0 : ℕ, ∀ i ≥ i0, ∀ x ∈ S, fseq i x ≤ f x + ε := by
  classical
  intro S hSclosed hSbdd hSsub ε hε
  -- Modify the sequence by taking the pointwise maximum with the target function.
  let gseq : ℕ → E → Real := fun i x => max (fseq i x) (f x)
  have hgseqconv : ∀ i, ConvexOn ℝ C (gseq i) := by
    intro i
    exact (hfseqconv i).sup hfconv
  have hgpoint :
      ∀ x ∈ C, ∃ l : Real, Filter.Tendsto (fun i => gseq i x) Filter.atTop (nhds l) := by
    intro x hxC
    refine ⟨f x, ?_⟩
    have : Filter.Tendsto (fun i => max (fseq i x) (f x)) Filter.atTop (nhds (f x)) :=
      tendsto_max_of_limsup_le (u := fun i => fseq i x) (a := f x) (hlimsup x hxC)
    simpa [gseq] using this
  rcases
      exists_limit_of_intrinsicInterior_eq_of_tendstoOn_dense (C := C) hCopen hCconv
        (f := gseq) hgseqconv (C' := C) (hC'sub := subset_rfl) (hCclosure := subset_closure)
        (hpoint := hgpoint) with
    ⟨f_lim, hf_lim_tendsto, hf_lim_conv, hU⟩
  -- Identify the limit function with `f` using pointwise uniqueness of limits.
  have hf_lim_eq : ∀ x ∈ C, f_lim x = f x := by
    intro x hxC
    have ht1 : Filter.Tendsto (fun i => gseq i x) Filter.atTop (nhds (f_lim x)) :=
      hf_lim_tendsto x hxC
    have ht2 : Filter.Tendsto (fun i => gseq i x) Filter.atTop (nhds (f x)) := by
      have :
          Filter.Tendsto (fun i => max (fseq i x) (f x)) Filter.atTop (nhds (f x)) :=
        tendsto_max_of_limsup_le (u := fun i => fseq i x) (a := f x) (hlimsup x hxC)
      simpa [gseq] using this
    exact tendsto_nhds_unique ht1 ht2
  -- Apply uniform convergence of `gseq` to `f_lim` and rewrite the limit as `f`.
  rcases hU S hSclosed hSbdd hSsub ε hε with ⟨N, hN⟩
  have hN' : ∀ i ≥ N, ∀ x ∈ S, ‖gseq i x - f x‖ < ε := by
    intro i hi x hxS
    have hxC : x ∈ C := hSsub hxS
    simpa [hf_lim_eq x hxC] using (hN i hi x hxS)
  have hle : ∀ i x, f x ≤ gseq i x := by
    intro i x
    simp [gseq]
  have hmaxle : ∀ i ≥ N, ∀ x ∈ S, gseq i x ≤ f x + ε :=
    le_add_of_uniform_norm_sub_lt_of_le (g := gseq) (f := f) (S := S) (ε := ε)
      (N := N) hN' hle
  refine ⟨N, ?_⟩
  intro i hi x hxS
  have h1 : gseq i x ≤ f x + ε := hmaxle i hi x hxS
  have h2 : fseq i x ≤ gseq i x := by
    simp [gseq]
  exact le_trans h2 h1

/-- If the pointwise extended-real limsup of a sequence of convex functions on an open convex
set `C` is bounded above by a real-valued convex function `f`, then eventually the sequence
is bounded above by `f + ε` uniformly on each closed bounded subset of `C` for each `ε > 0`. -/
theorem eventually_le_add_of_isOpen_of_limsup_le
    {C : Set E} (hCopen : IsOpen C) (hCconv : Convex ℝ C)
    {f : E → Real} (hfconv : ConvexOn ℝ C f)
    (fseq : ℕ → E → Real) (hfseqconv : ∀ i, ConvexOn ℝ C (fseq i))
    (hlimsup :
      ∀ x ∈ C, Filter.limsup (fun i : ℕ => (fseq i x : EReal)) Filter.atTop ≤ (f x : EReal)) :
    ∀ S : Set E,
      IsClosed S → Bornology.IsBounded S → S ⊆ C →
        ∀ ε : Real, 0 < ε → ∃ i0 : ℕ, ∀ i ≥ i0, ∀ x ∈ S, fseq i x ≤ f x + ε :=
  eventually_le_add_of_intrinsicInterior_eq_of_limsup_le
    (intrinsicInterior_subset.antisymm (by
      simpa only [hCopen.interior_eq] using (interior_subset_intrinsicInterior (𝕜 := ℝ) (s := C))))
    hCconv hfconv fseq hfseqconv hlimsup

/-- If a sequence of real-valued convex functions on a relatively open convex set `C` is pointwise
bounded on a dense subset of `C`, then a strictly increasing subsequence converges to a
convex function uniformly on every closed bounded subset of `C`. -/
theorem exists_subseq_limit_of_intrinsicInterior_eq_of_boundedOn_dense
    {C : Set E} (hCopen : intrinsicInterior ℝ C = C) (hCconv : Convex ℝ C)
    (f : ℕ → E → Real) (hfconv : ∀ i, ConvexOn ℝ C (f i))
    (hbounded :
      ∃ C' : Set E,
        C' ⊆ C ∧ C ⊆ closure C' ∧
          ∀ x ∈ C', Bornology.IsBounded (Set.range fun i : ℕ => f i x)) :
    ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
        ∃ f_lim : E → Real,
          ConvexOn ℝ C f_lim ∧
            ∀ S : Set E,
              IsClosed S → Bornology.IsBounded S → S ⊆ C →
                ∀ ε : Real, 0 < ε →
                  ∃ N : ℕ, ∀ i ≥ N, ∀ x ∈ S, ‖f (φ i) x - f_lim x‖ < ε := by
  classical
  rcases hbounded with ⟨C', hC'sub, hCclosure, hptbdd⟩
  by_cases hCempty : C = ∅
  · refine ⟨id, strictMono_id, ?_⟩
    refine ⟨fun _ => 0, ?_, ?_⟩
    · simpa using (convexOn_const (s := C) (c := (0 : Real)) hCconv)
    · intro S hSclosed hSbdd hSsub ε hε
      refine ⟨0, ?_⟩
      intro i hi x hxS
      have : x ∈ (∅ : Set E) := by
        simpa [hCempty] using hSsub hxS
      simp at this
  -- Reduce the dense set `C'` to a countable dense subset `C''`.
  rcases (TopologicalSpace.IsSeparable.of_separableSpace C').exists_countable_dense_subset with
    ⟨C'', hC''sub, hC''count, hC'closure⟩
  have hC''subC : C'' ⊆ C := fun x hx => hC'sub (hC''sub hx)
  have hCclosure'' : C ⊆ closure C'' := by
    intro x hxC
    have hxcl : x ∈ closure C' := hCclosure hxC
    have hcl : closure C' ⊆ closure C'' := by
      have : closure C' ⊆ closure (closure C'') := closure_mono hC'closure
      simpa [closure_closure] using this
    exact hcl hxcl
  rcases Function.exists_subseq_pointwise_tendsto_on_countable hC''count
      (fun x hx => hptbdd x (hC''sub hx)) with ⟨φ, hφ, hpoint⟩
  -- Upgrade pointwise convergence on the dense subset to uniform convergence on closed bounded sets.
  let fsub : ℕ → E → Real := fun i x => f (φ i) x
  have hfsubconv : ∀ i, ConvexOn ℝ C (fsub i) := by
    intro i
    simpa [fsub] using hfconv (φ i)
  rcases
      exists_limit_of_intrinsicInterior_eq_of_tendstoOn_dense (C := C) hCopen hCconv
        (f := fsub) hfsubconv (C' := C'') (hC'sub := hC''subC) (hCclosure := hCclosure'')
        (hpoint := hpoint) with
    ⟨f_lim, hf_lim_tendsto, hf_lim_conv, hU⟩
  refine ⟨φ, hφ, ⟨f_lim, hf_lim_conv, ?_⟩⟩
  intro S hSclosed hSbdd hSsub ε hε
  rcases hU S hSclosed hSbdd hSsub ε hε with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro i hi x hxS
  simpa [fsub] using hN i hi x hxS

/-- If a sequence of real-valued convex functions on an open convex set `C` is pointwise
bounded on a dense subset of `C`, then a strictly increasing subsequence converges to a
convex function uniformly on every closed bounded subset of `C`. -/
theorem exists_subseq_limit_of_isOpen_of_boundedOn_dense
    {C : Set E} (hCopen : IsOpen C) (hCconv : Convex ℝ C)
    (f : ℕ → E → Real) (hfconv : ∀ i, ConvexOn ℝ C (f i))
    (hbounded :
      ∃ C' : Set E,
        C' ⊆ C ∧ C ⊆ closure C' ∧
          ∀ x ∈ C', Bornology.IsBounded (Set.range fun i : ℕ => f i x)) :
    ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
        ∃ f_lim : E → Real,
          ConvexOn ℝ C f_lim ∧
            ∀ S : Set E,
              IsClosed S → Bornology.IsBounded S → S ⊆ C →
                ∀ ε : Real, 0 < ε →
                  ∃ N : ℕ, ∀ i ≥ N, ∀ x ∈ S, ‖f (φ i) x - f_lim x‖ < ε :=
  exists_subseq_limit_of_intrinsicInterior_eq_of_boundedOn_dense
    (intrinsicInterior_subset.antisymm (by
      simpa only [hCopen.interior_eq] using (interior_subset_intrinsicInterior (𝕜 := ℝ) (s := C))))
    hCconv f hfconv hbounded

end ConvexOn
