/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Simplex
public import ReasLib.Analysis.Convex.Polytope
import ReasLib.Analysis.Convex.Polyhedral.CoordinateOperations
import ReasLib.Analysis.Convex.MatrixPolyhedron.MinkowskiWeyl
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Local simplicial covers of polyhedra

A coordinate polytope is a finite union of simplices contained in it,
possibly of different dimensions. A polyhedron has such a cover locally
around each point. Intersecting it with a bounded coordinate box gives a
polytope whose simplices cover the original set within a neighborhood.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 20.
-/

public section

open Set
open scoped Matrix Topology

/-- A coordinate polytope is a finite union of contained simplices, whose dimensions
may vary. -/
theorem Set.IsPolytope.exists_finite_sUnion_simplex
    {n : ℕ} {P : Set (Fin n → ℝ)} (hP : P.IsPolytope ℝ) :
    ∃ 𝒮 : Set (Set (Fin n → ℝ)), 𝒮.Finite ∧
      (∀ Q ∈ 𝒮, ∃ m : ℕ, IsSimplex n m Q ∧ Q ⊆ P) ∧ ⋃₀ 𝒮 = P := by
  classical
  obtain ⟨S, hS, rfl⟩ := hP
  let pieces : Set (Finset (Fin n → ℝ)) :=
    {t | (↑t : Set (Fin n → ℝ)) ⊆ S ∧ t.Nonempty ∧
      AffineIndependent ℝ ((↑) : t → Fin n → ℝ)}
  have hpieces : pieces.Finite := by
    refine hS.toFinset.powerset.finite_toSet.subset ?_
    intro t ht
    apply Finset.mem_powerset.mpr
    intro y hy
    exact hS.mem_toFinset.mpr (ht.1 hy)
  let hull := fun t : Finset (Fin n → ℝ) => convexHull ℝ (↑t : Set (Fin n → ℝ))
  refine ⟨hull '' pieces, hpieces.image hull, ?_, ?_⟩
  · rintro Q ⟨t, ⟨htS, htne, htind⟩, rfl⟩
    let m := t.card - 1
    have hcard : t.card = m + 1 :=
      (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr htne)).symm
    let e : Fin (m + 1) ≃ t := (Finset.equivFinOfCardEq hcard).symm
    let v : Fin (m + 1) → Fin n → ℝ := Subtype.val ∘ e
    have hrange : range v = (↑t : Set (Fin n → ℝ)) := by
      rw [show range v = range ((↑) : t → Fin n → ℝ) from e.surjective.range_comp _]
      ext y
      exact ⟨fun ⟨z, hz⟩ => hz ▸ z.property, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
    exact ⟨m, ⟨v, htind.comp_embedding e.toEmbedding, congrArg (convexHull ℝ) hrange.symm⟩,
      convexHull_mono htS⟩
  · apply Subset.antisymm
    · intro y hy
      obtain ⟨Q, ⟨t, ht, rfl⟩, hy⟩ := mem_sUnion.mp hy
      exact convexHull_mono ht.1 hy
    · intro y hy
      rw [convexHull_eq_union] at hy
      simp only [exists_prop, mem_iUnion] at hy
      obtain ⟨t, htS, htind, hyt⟩ := hy
      have htne : t.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty.mp h] at hyt
        simpa using hyt
      exact mem_sUnion.mpr ⟨hull t, ⟨t, ⟨htS, htne, htind⟩, rfl⟩, hyt⟩

/-- Every coordinate polytope is locally simplicial. Its global finite cover works
on the whole space as a neighborhood of each point. -/
theorem Set.IsPolytope.locallySimplicial {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : P.IsPolytope ℝ) : P.LocallySimplicial n := by
  obtain ⟨𝒮, hfinite, hpieces, hunion⟩ := hP.exists_finite_sUnion_simplex
  intro x hx
  exact ⟨𝒮, univ, hfinite, Filter.univ_mem, hpieces, by rw [hunion]⟩

private theorem coordinateBox_polyhedral {n : ℕ} (x : Fin n → ℝ) :
    IsPolyhedralConvexSet n (Icc (fun i => x i - 1) (fun i => x i + 1)) := by
  refine ⟨Sum (Fin n) (Fin n), inferInstance,
    Sum.elim (fun i => Pi.single i 1) (fun i => -(Pi.single i 1)),
    Sum.elim (fun i => x i + 1) (fun i => -(x i - 1)), ?_⟩
  ext y
  simp only [mem_Icc, Pi.le_def, mem_iInter, Set.mem_ofPred_eq, Sum.forall, Sum.elim_inl,
    Sum.elim_inr, dotProduct_single_one, dotProduct_neg, neg_le_neg_iff]
  exact and_comm

private theorem coordinateBox_eq_closedBall {n : ℕ} (x : Fin n → ℝ) :
    Icc (fun i => x i - 1) (fun i => x i + 1) = Metric.closedBall x 1 := by
  ext y
  rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
  simp only [mem_Icc, Pi.le_def, Real.dist_eq, abs_le]
  constructor
  · rintro ⟨hl, hu⟩ i
    exact ⟨by linarith [hl i], by linarith [hu i]⟩
  · intro h
    exact ⟨fun i => by linarith [(h i).1], fun i => by linarith [(h i).2]⟩

private theorem coordinate_is_polyhedron {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : IsPolyhedralConvexSet n C) : is_polyhedron C := by
  obtain ⟨m, A, b, rfl⟩ := (isPolyhedralConvexSet_iff_exists_finite_halfspaces n C).mp hC
  refine ⟨m, A, b, ?_⟩
  ext y
  simp only [mem_iInter, Set.mem_ofPred_eq, mem_primal_feasible_region_iff]
  change (∀ i, y ⬝ᵥ A i ≤ b i) ↔ ∀ i, A i ⬝ᵥ y ≤ b i
  simp_rw [dotProduct_comm y]

/-- Every polyhedral convex set in real coordinate space is locally simplicial.
A bounded section around each point supplies a finite family of contained simplices. -/
theorem IsPolyhedralConvexSet.locallySimplicial {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : IsPolyhedralConvexSet n C) : C.LocallySimplicial n := by
  intro x hx
  let B := Icc (fun i => x i - 1) (fun i => x i + 1)
  have hB : B = Metric.closedBall x 1 := coordinateBox_eq_closedBall x
  have hbounded : Bornology.IsBounded (C ∩ B) := by
    rw [hB]
    exact Metric.isBounded_closedBall.subset inter_subset_right
  have hpoly : (C ∩ B).IsPolytope ℝ :=
    (polytope_iff_bounded_polyhedron (C ∩ B)).mpr
      ⟨coordinate_is_polyhedron (hC.inter (coordinateBox_polyhedral x)), hbounded⟩
  obtain ⟨𝒮, hfinite, hpieces, hunion⟩ := hpoly.exists_finite_sUnion_simplex
  have hU : Metric.ball x 1 ⊆ B := by
    rw [hB]
    exact Metric.ball_subset_closedBall
  refine ⟨𝒮, Metric.ball x 1, hfinite, Metric.ball_mem_nhds _ zero_lt_one, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨m, hm, hsub⟩ := hpieces Q hQ
    exact ⟨m, hm, hsub.trans inter_subset_left⟩
  · rw [hunion]
    exact Subset.antisymm (inter_subset_inter_right _ inter_subset_left)
      (fun y hy => ⟨hy.1, hy.2, hU hy.1⟩)

/-- In every dimension, coordinate polyhedral convex sets and coordinate polytopes are
locally simplicial. -/
theorem polyhedral_and_polytope_locallySimplicial (n : ℕ) :
    (∀ C : Set (Fin n → ℝ), IsPolyhedralConvexSet n C → C.LocallySimplicial n) ∧
    (∀ P : Set (Fin n → ℝ), P.IsPolytope ℝ → P.LocallySimplicial n) :=
  ⟨fun _ hC => hC.locallySimplicial, fun _ hP => hP.locallySimplicial⟩
