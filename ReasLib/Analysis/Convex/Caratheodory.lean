/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import ReasLib.Analysis.Convex.StandardSimplex
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Choose
import ReasLib.Analysis.Convex.FiniteCombination

/-!
# Carathéodory's theorem and sparse convex combinations

Every point in a finite-dimensional convex hull lies in the hull of an
affinely independent subset with at most one more point than the affine
dimension. In the hull of a union of convex sets, a sparse representation
can use points taken from distinct labeled sets. For a finite family in
`ℝⁿ` with real costs, a convex combination can be reduced to at most `n + 1`
indices while preserving its barycenter and keeping the weighted cost at
most its original value.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 3.14.
-/

public section

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable {E : Type*} [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]

/-- In a finite-dimensional vector space over an ordered field, a point in the convex hull of
`X` lies in the convex hull of an affinely independent finite subset of `X`. Its cardinality
is at most one plus the dimension of the direction of `affineSpan 𝕜 X`. -/
theorem exists_affineIndependent_convexCombination_of_mem_convexHull
    {X : Set E} {v : E} (hv : v ∈ convexHull 𝕜 X) :
    ∃ t : Finset E,
      (t : Set E) ⊆ X ∧
      AffineIndependent 𝕜 ((↑) : t → E) ∧
      v ∈ convexHull 𝕜 (t : Set E) ∧
      t.card ≤ Module.finrank 𝕜 (affineSpan 𝕜 X).direction + 1 := by
  let t := Caratheodory.minCardFinsetOfMemConvexHull hv
  refine ⟨t, Caratheodory.minCardFinsetOfMemConvexHull_subseteq hv,
    Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hv,
    Caratheodory.mem_minCardFinsetOfMemConvexHull hv, ?_⟩
  have ht_card :
      Fintype.card t ≤ Module.finrank 𝕜 (vectorSpan 𝕜 (Set.range ((↑) : t → E))) + 1 := by
    simpa using
      (Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hv).card_le_finrank_succ
  have ht_range_subset : Set.range ((↑) : t → E) ⊆ X := by
    rw [Subtype.range_coe_subtype]
    exact Caratheodory.minCardFinsetOfMemConvexHull_subseteq hv
  have ht_finrank :
      Module.finrank 𝕜 (vectorSpan 𝕜 (Set.range ((↑) : t → E))) ≤
        Module.finrank 𝕜 (affineSpan 𝕜 X).direction := by
    rw [direction_affineSpan]
    exact Submodule.finrank_mono (vectorSpan_mono 𝕜 ht_range_subset)
  have ht_bound :
      Fintype.card t ≤ Module.finrank 𝕜 (affineSpan 𝕜 X).direction + 1 :=
    ht_card.trans <| by simpa [add_comm] using add_le_add_right ht_finrank 1
  simpa using ht_bound

open scoped BigOperators

/-- An affinely independent family in `ℝⁿ` has cardinality at most `n + 1`. -/
lemma caratheodory_aux_card_le_n_add_one {n : Nat} {ι : Type _} [Fintype ι]
    {z : ι → Fin n → Real} (hz : AffineIndependent ℝ z) :
    Fintype.card ι ≤ n + 1 := by
  classical
  have hcard :
      Fintype.card ι ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range z)) + 1 :=
    AffineIndependent.card_le_finrank_succ hz
  have hfinrank :
      Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤
        Module.finrank ℝ (Fin n → Real) := by
    simpa using
      (Submodule.finrank_mono (le_top :
        vectorSpan ℝ (Set.range z) ≤ (⊤ : Submodule ℝ (Fin n → Real))))
  have hcard' :
      Fintype.card ι ≤ Module.finrank ℝ (Fin n → Real) + 1 := by
    exact le_trans hcard (Nat.add_le_add_right hfinrank 1)
  have hdim : Module.finrank ℝ (Fin n → Real) = n := by
    simp
  simpa [hdim] using hcard'

/-- Reindexing a finite family along its equivalence with `Fin` preserves simplex weights
and their weighted sum. -/
private lemma reindex_convex_weights_to_fin {n : Nat} {S : Set (Fin n → Real)} {x : Fin n → Real}
    {ι : Type _} [Fintype ι] (z : ι → Fin n → Real) (w : ι → Real)
    (hzS : Set.range z ⊆ S) (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hw_x : ∑ i, w i • z i = x) :
    ∃ (x' : Fin (Fintype.card ι) → Fin n → Real) (w' : Fin (Fintype.card ι) → Real),
      (∀ i, x' i ∈ S) ∧ w' ∈ standardSimplex ℝ (Fin (Fintype.card ι)) ∧
        x = ∑ j, w' j • x' j := by
  classical
  let m := Fintype.card ι
  let e : ι ≃ Fin m := Fintype.equivFin ι
  let x' : Fin m → Fin n → Real := fun j => z (e.symm j)
  let w' : Fin m → Real := fun j => w (e.symm j)
  refine ⟨x', w', ?_, ?_, ?_⟩
  · intro j
    apply hzS
    exact ⟨e.symm j, rfl⟩
  · refine ⟨?_, ?_⟩
    · intro j
      exact le_of_lt (hw_pos (e.symm j))
    · have hsum' : (∑ j, w' j) = ∑ i, w i := by
        simpa [w'] using (Equiv.sum_comp e.symm (fun i => w i))
      calc
        ∑ j, w' j = ∑ i, w i := hsum'
        _ = 1 := hw_sum
  · have hsum' : (∑ j, w' j • x' j) = ∑ i, w i • z i := by
      simpa [w', x'] using (Equiv.sum_comp e.symm (fun i => w i • z i))
    exact (hsum'.trans hw_x).symm

/-- Each point in the convex hull of a subset of `ℝⁿ` is a weighted sum of at most
`n + 1` points of that subset, with nonnegative coefficients totaling one. -/
theorem caratheodory {n : Nat} {S : Set (Fin n → Real)} {x : Fin n → Real} :
    x ∈ convexHull ℝ S →
      ∃ m : Nat, m ≤ n + 1 ∧
        ∃ (x' : Fin m → Fin n → Real) (w : Fin m → Real),
          (∀ i, x' i ∈ S) ∧ w ∈ standardSimplex ℝ (Fin m) ∧ x = ∑ i, w i • x' i := by
  intro hx
  classical
  obtain ⟨ι, _inst, z, w, hzS, hz_aff, hw_pos, hw_sum, hw_x⟩ :=
    eq_pos_convex_span_of_mem_convexHull hx
  have hm_le : Fintype.card ι ≤ n + 1 :=
    caratheodory_aux_card_le_n_add_one (n := n) (z := z) hz_aff
  obtain ⟨x', w', hx'S, hw', hx_eq⟩ :=
    reindex_convex_weights_to_fin (n := n) (S := S) (x := x)
      z w hzS hw_pos hw_sum hw_x
  refine ⟨Fintype.card ι, hm_le, x', w', hx'S, hw', hx_eq⟩

namespace ReasLib.Analysis.Convex

/-- A point in the convex hull of a finite family with injective set labels has a
convex representation by affinely independent points with distinct labels, using at most
one more point than the dimension of the ambient real module. -/
lemma exists_affineIndependent_combination_of_mem_range
    {k : Nat} {V I : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Cᵢ : I → Set V)
    {idx : Fin k → I} {p : Fin k → V} {x : V}
    (hidx : Function.Injective idx) (hp : ∀ j, p j ∈ Cᵢ (idx j))
    (hx : x ∈ convexHull ℝ (Set.range p)) :
    ∃ m : Nat, m ≤ Module.finrank ℝ V + 1 ∧
      ∃ (idx' : Fin m → I) (p' : Fin m → V) (w : Fin m → Real),
        Function.Injective idx' ∧ (∀ j, p' j ∈ Cᵢ (idx' j)) ∧
          AffineIndependent ℝ p' ∧ w ∈ standardSimplex ℝ (Fin m) ∧ x = ∑ j, w j • p' j := by
  classical
  obtain ⟨ι, _inst, z, w, hz_range, hz_aff, hw_pos, hw_sum, hw_x⟩ :=
    eq_pos_convex_span_of_mem_convexHull hx
  have hdim : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ V := by
    simpa using Submodule.finrank_mono (le_top :
      vectorSpan ℝ (Set.range z) ≤ (⊤ : Submodule ℝ V))
  have hm_le : Fintype.card ι ≤ Module.finrank ℝ V + 1 :=
    hz_aff.card_le_finrank_succ.trans (Nat.add_le_add_right hdim 1)
  have hchoice : ∀ i, ∃ j, z i = p j := by
    intro i
    rcases hz_range ⟨i, rfl⟩ with ⟨j, hj⟩
    exact ⟨j, hj.symm⟩
  choose jOf hjOf using hchoice
  let idx0 : ι → I := fun i => idx (jOf i)
  have hidx0 : Function.Injective idx0 := by
    intro i1 i2 h
    have hj : jOf i1 = jOf i2 := hidx (by simpa [idx0] using h)
    have hz_inj : Function.Injective z := hz_aff.injective
    apply hz_inj
    calc
      z i1 = p (jOf i1) := hjOf i1
      _ = p (jOf i2) := by simp [hj]
      _ = z i2 := (hjOf i2).symm
  let m : Nat := Fintype.card ι
  let e : ι ≃ Fin m := Fintype.equivFin ι
  let p' : Fin m → V := fun j => z (e.symm j)
  let w' : Fin m → Real := fun j => w (e.symm j)
  let idx' : Fin m → I := fun j => idx0 (e.symm j)
  have hidx' : Function.Injective idx' := by
    intro j1 j2 h
    have h' : idx0 (e.symm j1) = idx0 (e.symm j2) := by
      simpa [idx'] using h
    have h'' : e.symm j1 = e.symm j2 := hidx0 h'
    exact e.symm.injective h''
  have hp' : ∀ j, p' j ∈ Cᵢ (idx' j) := by
    intro j
    have : p (jOf (e.symm j)) ∈ Cᵢ (idx (jOf (e.symm j))) := hp (jOf (e.symm j))
    simpa [p', idx', idx0, hjOf] using this
  have h_aff' : AffineIndependent ℝ p' := by
    simpa [p'] using! (AffineIndependent.comp_embedding (f := e.symm.toEmbedding) hz_aff)
  have hw' : w' ∈ standardSimplex ℝ (Fin m) := by
    refine ⟨?_, ?_⟩
    · intro j
      exact le_of_lt (hw_pos (e.symm j))
    · have hsum' : (∑ j, w' j) = ∑ i, w i := by
        simpa [w'] using (Equiv.sum_comp e.symm (fun i => w i))
      calc
        ∑ j, w' j = ∑ i, w i := hsum'
        _ = 1 := hw_sum
  have hx_eq : x = (∑ j, w' j • p' j) := by
    have hsum' : (∑ j, w' j • p' j) = ∑ i, w i • z i := by
      simpa [w', p'] using (Equiv.sum_comp e.symm (fun i => w i • z i))
    calc
      x = ∑ i, w i • z i := by
        simpa using hw_x.symm
      _ = ∑ j, w' j • p' j := by
        symm
        exact hsum'
  refine ⟨m, ?_, idx', p', w', hidx', hp', h_aff', hw', hx_eq⟩
  simpa [m] using hm_le

/-- A point in the convex hull of an arbitrary union of convex sets in a finite-dimensional
real module is a convex combination of at most `Module.finrank ℝ V + 1` affinely independent
points, each from a different labeled set. -/
theorem exists_affineIndependent_combination_of_mem_iUnion
    {V I : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Cᵢ : I → Set V) (hconv : ∀ i, Convex ℝ (Cᵢ i))
    {x : V} :
    x ∈ convexHull ℝ (⋃ i, Cᵢ i) →
      ∃ m : Nat, m ≤ Module.finrank ℝ V + 1 ∧
        ∃ (idx : Fin m → I) (p : Fin m → V) (w : Fin m → Real),
          Function.Injective idx ∧ (∀ j, p j ∈ Cᵢ (idx j)) ∧
            AffineIndependent ℝ p ∧ w ∈ standardSimplex ℝ (Fin m) ∧ x = ∑ j, w j • p j := by
  intro hx
  obtain ⟨k, idx, p, w, hidx, hp, hw, hx_eq⟩ :=
    ReasLib.Analysis.Convex.exists_injective_combination_of_mem_convexHull_iUnion
      Cᵢ hconv hx
  have hx_range : x ∈ convexHull ℝ (Set.range p) :=
    weighted_sum_mem_convexHull_range (a := p) w hw.1 hw.2 hx_eq
  exact exists_affineIndependent_combination_of_mem_range Cᵢ hidx hp hx_range

/-- In ℝⁿ, a convex combination with nonzero weights can be reduced to at most `n + 1`
affinely independent points selected from the original family. The new weights preserve
the barycenter and do not increase the real linear objective determined by `a`. -/
lemma exists_affineIndependent_combination_obj_le {n k : Nat}
    {p : Fin k → Fin n → Real} {w : Fin k → Real} {x : Fin n → Real} {a : Fin k → Real}
    (hw : w ∈ standardSimplex ℝ (Fin k)) (hwnz : ∀ i, w i ≠ 0)
    (hx : x = ∑ i, w i • p i) :
    ∃ m : Nat, m ≤ n + 1 ∧
      ∃ (e : Fin m ↪ Fin k) (w' : Fin m → Real),
        w' ∈ standardSimplex ℝ (Fin m) ∧
          (∀ j, w' j ≠ 0) ∧
          x = ∑ j, w' j • p (e j) ∧
          AffineIndependent ℝ (fun j => p (e j)) ∧
          (∑ j, w' j * a (e j) ≤ ∑ i, w i * a i) := by
  classical
  let P : Nat → Prop := fun k =>
    ∀ {p : Fin k → Fin n → Real} {w : Fin k → Real} {x : Fin n → Real} {a : Fin k → Real},
      w ∈ standardSimplex ℝ (Fin k) → (∀ i, w i ≠ 0) → x = ∑ i, w i • p i →
        ∃ m : Nat, m ≤ n + 1 ∧
          ∃ (e : Fin m ↪ Fin k) (w' : Fin m → Real),
            w' ∈ standardSimplex ℝ (Fin m) ∧
              (∀ j, w' j ≠ 0) ∧
              x = ∑ j, w' j • p (e j) ∧
              AffineIndependent ℝ (fun j => p (e j)) ∧
              (∑ j, w' j * a (e j) ≤ ∑ i, w i * a i)
  have hP : P k := by
    refine Nat.strong_induction_on (p := P) k ?_
    intro k ih p w x a hw hwnz hx
    by_cases hAff : AffineIndependent ℝ p
    ·
      have hm : k ≤ n + 1 := by
        simpa using (caratheodory_aux_card_le_n_add_one (n := n) (z := p) hAff)
      let e : Fin k ↪ Fin k :=
        { toFun := fun i => i
          inj' := by intro i j h; simpa using h }
      refine ⟨k, hm, e, w, hw, hwnz, ?_, hAff, ?_⟩
      · exact hx
      · exact le_rfl
    ·
      cases k with
      | zero =>
          rcases hw with ⟨_, hsum⟩
          simp at hsum
      | succ m =>
          have hw' : w ∈ standardSimplex ℝ (Fin (m + 1)) := by simpa using hw
          have hx' : x = ∑ i, w i • p i := hx
          have hdep : ¬ AffineIndependent ℝ p := hAff
          rcases
              ReasLib.Analysis.Convex.exists_zero_weight_of_not_affineIndependent a hw' hwnz hx' hdep with
            ⟨i0, w1, hw1, hx1, hw1_i0, hobj_le1⟩
          rcases
              exists_embedding_drop_zero_weights (p := p) (w := w1) (x := x)
                (a := a) hw1 hx1 ⟨i0, hw1_i0⟩ with
            ⟨k', e1, w2, hw2, hwnz2, hx2, hobj_eq2, hk'⟩
          have hih :=
            ih k' hk' (p := fun j => p (e1 j)) (w := w2) (x := x)
              (a := fun j => a (e1 j)) hw2 hwnz2 hx2
          rcases hih with ⟨m', hm', e2, w3, hw3, hwnz3, hx3, hAff3, hobj_le3⟩
          let e : Fin m' ↪ Fin (m + 1) :=
            { toFun := fun j => e1 (e2 j)
              inj' := by
                intro i j h
                exact e2.injective (e1.injective h) }
          refine ⟨m', hm', e, w3, hw3, hwnz3, ?_, hAff3, ?_⟩
          · exact hx3
          ·
            have hobj_le3' :
                ∑ j, w3 j * a (e j) ≤ ∑ i, w2 i * a (e1 i) := by
              exact hobj_le3
            have hobj_le2 : ∑ i, w2 i * a (e1 i) ≤ ∑ i, w1 i * a i := by
              exact le_of_eq hobj_eq2
            exact le_trans hobj_le3' (le_trans hobj_le2 hobj_le1)
  exact hP hw hwnz hx

/-- A convex combination of points in ℝⁿ with real costs can retain at most `n + 1`
indices and choose simplex weights with the same barycenter and no greater weighted cost. -/
lemma exists_shorter_convexCombination_obj_le {n k : Nat}
    {p : Fin k → Fin n → Real} {w : Fin k → Real} {x : Fin n → Real} {a : Fin k → Real}
    (hw : w ∈ standardSimplex ℝ (Fin k)) (hx : x = (∑ i, w i • p i)) :
    ∃ m : Nat, m ≤ n + 1 ∧
      ∃ (e : Fin m ↪ Fin k) (w' : Fin m → Real),
        w' ∈ standardSimplex ℝ (Fin m) ∧
          x = (∑ j, w' j • p (e j)) ∧
          (∑ j, w' j * a (e j) ≤ ∑ i, w i * a i) := by
  classical
  by_cases hzero : ∃ i, w i = 0
  ·
    rcases
        ReasLib.Analysis.Convex.exists_embedding_drop_zero_weights (p := p) (w := w) (x := x) (a := a)
          hw hx hzero with
      ⟨k', e1, w1, hw1, hwnz1, hx1, hobj_eq1, _hk'⟩
    rcases
        ReasLib.Analysis.Convex.exists_affineIndependent_combination_obj_le (n := n) (k := k') (p := fun j => p (e1 j))
          (w := w1) (x := x) (a := fun j => a (e1 j)) hw1 hwnz1 hx1 with
      ⟨m, hm, e2, w2, hw2, _hwnz2, hx2, _hAff2, hobj_le2⟩
    let e : Fin m ↪ Fin k :=
      { toFun := fun j => e1 (e2 j)
        inj' := by
          intro i j h
          exact e2.injective (e1.injective h) }
    have hobj_le2' :
        ∑ j, w2 j * a (e j) ≤ ∑ i, w1 i * a (e1 i) := by
      exact hobj_le2
    have hobj_le1 : ∑ i, w1 i * a (e1 i) ≤ ∑ i, w i * a i := by
      exact le_of_eq hobj_eq1
    refine ⟨m, hm, e, w2, hw2, ?_, ?_⟩
    · exact hx2
    · exact le_trans hobj_le2' hobj_le1
  ·
    have hwnz : ∀ i, w i ≠ 0 := by
      intro i
      by_contra hi
      exact hzero ⟨i, hi⟩
    rcases
        ReasLib.Analysis.Convex.exists_affineIndependent_combination_obj_le (n := n) (k := k) (p := p) (w := w)
          (x := x) (a := a) hw hwnz hx with
      ⟨m, hm, e, w', hw', _hwnz', hx', _hAff', hobj_le⟩
    refine ⟨m, hm, e, w', hw', ?_, hobj_le⟩
    exact hx'

end ReasLib.Analysis.Convex
