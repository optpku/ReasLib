/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yunfei Zhang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.EpigraphHull
public import ReasLib.Analysis.Convex.StandardSimplex
public import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Data.EReal.BigOperators
import ReasLib.Analysis.Convex.Caratheodory
import ReasLib.Analysis.Convex.FiniteCombination
import ReasLib.Data.EReal.FiniteSum
import ReasLib.Data.EReal.RealBounds
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order
import ReasLib.Data.EReal.PositiveScaling
import ReasLib.LinearAlgebra.Matrix.DotProduct

/-!
# Carathéodory formulas for convex hulls of functions

The convex hull of a family of proper extended-real convex functions on
`ℝⁿ` is an infimum of weighted costs over convex combinations of at most
`n + 1` affinely independent points. The function labels may repeat.
For a single function that never takes `⊥`, the formula uses `n + 1`
points and allows zero weights.

At nonzero vectors, corresponding formulas for the generated positively
homogeneous convex hull use linear combinations with positive or
nonnegative coefficients. In the family case, a point of the effective
domain has such a representation using points from the original domains.
Consequently a linear functional that vanishes on those domains also
vanishes on the generated domain.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 17 and 21.
-/

public section

open scoped BigOperators

namespace ReasLib.Analysis.Convex

/-- Reindex a finset convex combination to `Fin k` with nonzero weights while
preserving its barycenter and extended-real weighted cost. -/
private lemma reindex_finset_weights_preserving_cost
    {n : Nat} {ι : Type*} {f : ι → (Fin n → Real) → EReal}
    {x : Fin n → Real} {z : EReal}
    {s : Finset ι} {lam : ι → Real} {x' : ι → Fin n → Real}
    (h0 : ∀ i, 0 ≤ lam i)
    (hsum1 : s.sum (fun i => lam i) = 1)
    (hsumx : s.sum (fun i => lam i • x' i) = x)
    (hz : z = s.sum (fun i => ((lam i : Real) : EReal) * f i (x' i))) :
    ∃ k : Nat, ∃ (idx : Fin k → ι) (p : Fin k → Fin n → Real) (w : Fin k → Real),
      w ∈ standardSimplex ℝ (Fin k) ∧ (∀ j, w j ≠ 0) ∧ x = ∑ j, w j • p j ∧
      z = ∑ j, ((w j : Real) : EReal) * f (idx j) (p j) := by
  classical
  let t : Finset ι := s.filter (fun i => lam i ≠ 0)
  have hsum_t :
      t.sum (fun i => lam i) = s.sum (fun i => lam i) := by
    have hsum_filter :=
      (Finset.sum_filter (s := s) (p := fun i => lam i ≠ 0) (f := fun i => lam i))
    have hsum_if :
        s.sum (fun i => if lam i ≠ 0 then lam i else 0) =
          s.sum (fun i => lam i) := by
      refine Finset.sum_congr rfl ?_
      intro i _hi
      by_cases h : lam i = 0 <;> simp [h]
    calc
      t.sum (fun i => lam i) =
          s.sum (fun i => if lam i ≠ 0 then lam i else 0) := by
        simpa [t] using hsum_filter
      _ = s.sum (fun i => lam i) := hsum_if
  have hsum_t_x :
      t.sum (fun i => lam i • x' i) = s.sum (fun i => lam i • x' i) := by
    have hsum_filter :=
      (Finset.sum_filter (s := s) (p := fun i => lam i ≠ 0)
        (f := fun i => lam i • x' i))
    have hsum_if :
        s.sum (fun i => if lam i ≠ 0 then lam i • x' i else 0) =
          s.sum (fun i => lam i • x' i) := by
      refine Finset.sum_congr rfl ?_
      intro i _hi
      by_cases h : lam i = 0 <;> simp [h]
    calc
      t.sum (fun i => lam i • x' i) =
          s.sum (fun i => if lam i ≠ 0 then lam i • x' i else 0) := by
        simpa [t] using hsum_filter
      _ = s.sum (fun i => lam i • x' i) := hsum_if
  have hsum_t_z :
      t.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) =
        s.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) := by
    have hsum_filter :=
      (Finset.sum_filter (s := s) (p := fun i => lam i ≠ 0)
        (f := fun i => ((lam i : Real) : EReal) * f i (x' i)))
    have hsum_if :
        s.sum (fun i =>
          if lam i ≠ 0 then ((lam i : Real) : EReal) * f i (x' i) else 0) =
          s.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) := by
      refine Finset.sum_congr rfl ?_
      intro i _hi
      by_cases h : lam i = 0 <;> simp [h]
    calc
      t.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) =
          s.sum (fun i =>
            if lam i ≠ 0 then ((lam i : Real) : EReal) * f i (x' i) else 0) := by
        simpa [t] using hsum_filter
      _ = s.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) := hsum_if
  let k : Nat := t.card
  let e : t ≃ Fin k := t.equivFin
  let idx : Fin k → ι := fun j => (e.symm j).1
  let p : Fin k → Fin n → Real := fun j => x' (e.symm j).1
  let w : Fin k → Real := fun j => lam (e.symm j).1
  have hwnz : ∀ j, w j ≠ 0 := by
    intro j
    have hmem : (e.symm j).1 ∈ t := (e.symm j).2
    have hmem' : lam (e.symm j).1 ≠ 0 := (Finset.mem_filter.mp hmem).2
    simpa [w] using hmem'
  have hw_nonneg : ∀ j, 0 ≤ w j := by
    intro j
    simpa [w] using h0 (e.symm j).1
  have hsum_subtype :
      t.sum (fun i => lam i) = ∑ i : t, lam i.1 := by
    refine
      (Finset.sum_subtype (s := t) (p := fun i => i ∈ t) (f := fun i => lam i) ?_)
    intro i
    simp
  have hsum_subtype_x :
      t.sum (fun i => lam i • x' i) = ∑ i : t, lam i.1 • x' i.1 := by
    refine
      (Finset.sum_subtype (s := t) (p := fun i => i ∈ t)
        (f := fun i => lam i • x' i) ?_)
    intro i
    simp
  have hsum_subtype_z :
      t.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) =
        ∑ i : t, ((lam i.1 : Real) : EReal) * f i.1 (x' i.1) := by
    refine
      (Finset.sum_subtype (s := t) (p := fun i => i ∈ t)
        (f := fun i => ((lam i : Real) : EReal) * f i (x' i)) ?_)
    intro i
    simp
  have hsum_w : ∑ j, w j = 1 := by
    have hsum_equiv :
        ∑ j, w j = ∑ i : t, lam i.1 := by
      simpa [w] using (Equiv.sum_comp e.symm (fun i : t => lam i.1))
    calc
      ∑ j, w j = ∑ i : t, lam i.1 := hsum_equiv
      _ = t.sum (fun i => lam i) := by symm; exact hsum_subtype
      _ = s.sum (fun i => lam i) := hsum_t
      _ = 1 := hsum1
  have hw : w ∈ standardSimplex ℝ (Fin k) := ⟨hw_nonneg, hsum_w⟩
  have hx_sum : x = ∑ j, w j • p j := by
    have hsum_equiv :
        ∑ j, w j • p j = ∑ i : t, lam i.1 • x' i.1 := by
      simpa [w, p] using (Equiv.sum_comp e.symm (fun i : t => lam i.1 • x' i.1))
    have hx_t : t.sum (fun i => lam i • x' i) = x := by
      calc
        t.sum (fun i => lam i • x' i) = s.sum (fun i => lam i • x' i) := hsum_t_x
        _ = x := hsumx
    calc
      x = t.sum (fun i => lam i • x' i) := by symm; exact hx_t
      _ = ∑ i : t, lam i.1 • x' i.1 := hsum_subtype_x
      _ = ∑ j, w j • p j := by symm; exact hsum_equiv
  have hz_sum : z = ∑ j, ((w j : Real) : EReal) * f (idx j) (p j) := by
    have hsum_equiv :
        ∑ j, ((w j : Real) : EReal) * f (idx j) (p j) =
          ∑ i : t, ((lam i.1 : Real) : EReal) * f i.1 (x' i.1) := by
      simpa [w, idx, p] using
        (Equiv.sum_comp e.symm
          (fun i : t => ((lam i.1 : Real) : EReal) * f i.1 (x' i.1)))
    have hz_t : t.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) = z := by
      calc
        t.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) =
            s.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) := hsum_t_z
        _ = z := by simp [hz]
    calc
      z = t.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) := by
            symm
            exact hz_t
      _ = ∑ i : t, ((lam i.1 : Real) : EReal) * f i.1 (x' i.1) := hsum_subtype_z
      _ = ∑ j, ((w j : Real) : EReal) * f (idx j) (p j) := by
            symm
            exact hsum_equiv
  refine ⟨k, idx, p, w, hw, hwnz, hx_sum, hz_sum⟩

/-- The convex hull of a family of proper extended-real convex functions on ℝⁿ is the
pointwise infimum of the weighted costs over convex combinations of at most `n + 1`
affinely independent points with nonzero weights. The function labels may repeat. -/
theorem convexHullFunctionFamily_eq_sInf_affineIndependent
    {n : Nat} {ι : Type*} {f : ι → (Fin n → Real) → EReal}
    (hf : ∀ i, ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) (f i)) :
    ∀ x : Fin n → Real,
      convexHullFunctionFamily f x =
        sInf { z : EReal |
          ∃ m : Nat, m ≤ n + 1 ∧
            ∃ (idx : Fin m → ι) (x' : Fin m → Fin n → Real) (w : Fin m → Real),
              w ∈ standardSimplex ℝ (Fin m) ∧
                (∀ j, w j ≠ 0) ∧
                x = ∑ j, w j • x' j ∧
                AffineIndependent ℝ x' ∧
                z = ∑ j, ((w j : Real) : EReal) * f (idx j) (x' j) } := by
  classical
  intro x
  by_cases hI : Nonempty ι
  ·
    classical
    let B0 : Set EReal :=
      { z : EReal |
        ∃ (s : Finset ι) (lam : ι → Real) (x' : ι → (Fin n → Real)),
          (∀ i, 0 ≤ lam i) ∧
          (∀ i, i ∉ s → lam i = 0) ∧
          (s.sum (fun i => lam i) = 1) ∧
          (s.sum (fun i => lam i • x' i) = x) ∧
          z = s.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) }
    let B1 : Set EReal :=
      { z : EReal |
        ∃ m : Nat, m ≤ n + 1 ∧
          ∃ (idx : Fin m → ι) (x' : Fin m → Fin n → Real) (w : Fin m → Real),
            w ∈ standardSimplex ℝ (Fin m) ∧
              (∀ j, w j ≠ 0) ∧
              x = ∑ j, w j • x' j ∧
              AffineIndependent ℝ x' ∧
              z = ∑ j, ((w j : Real) : EReal) * f (idx j) (x' j) }
    -- Coalesce a `B1` witness to a finset witness in `B0` with no larger objective.
    have coalesce_B1_to_B0_le :
        ∀ {z}, z ∈ B1 → ∃ z0, z0 ∈ B0 ∧ z0 ≤ z := by
      intro z hz
      rcases hz with ⟨m, _hm_le, idx, x', w, hw, hwnz, hxcomb, _hAff, hz⟩
      by_cases hz_top : z = ⊤
      · obtain ⟨i0⟩ := hI
        let s : Finset ι := {i0}
        let lam : ι → Real := fun i => if i = i0 then 1 else 0
        let x'' : ι → Fin n → Real := fun _ => x
        let z0 : EReal := s.sum (fun i => ((lam i : Real) : EReal) * f i (x'' i))
        have h0 : ∀ i, 0 ≤ lam i := by
          intro i
          by_cases hi : i = i0
          · simp [lam, hi]
          · simp [lam, hi]
        have hsupport : ∀ i, i ∉ s → lam i = 0 := by
          intro i hi
          have hi' : i ≠ i0 := by
            intro hi0
            apply hi
            simp [s, hi0]
          simp [lam, hi']
        have hsum1 : s.sum (fun i => lam i) = 1 := by
          simp [s, lam]
        have hsumx : s.sum (fun i => lam i • x'' i) = x := by
          simp [s, lam, x'']
        refine ⟨z0, ?_, ?_⟩
        · exact ⟨s, lam, x'', h0, hsupport, hsum1, hsumx, rfl⟩
        · simp [hz_top]
      · rcases hw with ⟨hw_nonneg, hw_sum⟩
        let μ' : Fin m → Real := fun j => (f (idx j) (x' j)).toReal
        let μ : Real := ∑ j, w j * μ' j
        have hsum1 : Finset.univ.sum (fun j => w j) = 1 := by
          simpa using hw_sum
        have hsumx : Finset.univ.sum (fun j => w j • x' j) = x := by
          exact hxcomb.symm
        have hsumμ : Finset.univ.sum (fun j => w j * μ' j) = μ := by
          simp [μ]
        have hnot_bot : ∀ j, f (idx j) (x' j) ≠ ⊥ := by
          intro j
          exact (hf (idx j)).2.2 (x' j) (by simp)
        have hnot_top : ∀ j, f (idx j) (x' j) ≠ ⊤ := by
          intro j
          exact EReal.ne_top_of_pos_weighted_sum_ne_top Finset.univ w
            (fun i => f (idx i) (x' i))
            (fun i _ => lt_of_le_of_ne (hw_nonneg i) (hwnz i).symm)
            (fun i _ => hnot_bot i) (by rwa [← hz]) j (Finset.mem_univ j)
        have hle : ∀ j, f (idx j) (x' j) ≤ (μ' j : EReal) := by
          intro j
          have htop : f (idx j) (x' j) ≠ ⊤ := hnot_top j
          simpa [μ'] using
            (EReal.le_coe_toReal (x := f (idx j) (x' j)) htop)
        rcases
            merge_epigraph_combo_finset (f := f) (hf := hf) (idx := idx) (lam := w) (x' := x')
              (μ' := μ') (x := x) (μ := μ) hw_nonneg hsum1 hsumx hsumμ hle with
          ⟨s, lam', x'', μ'', h0', hzero', hsum1', hsumx', hsumμ', hle'⟩
        let z0 : EReal := s.sum (fun i => ((lam' i : Real) : EReal) * f i (x'' i))
        have hz0mem : z0 ∈ B0 := by
          exact ⟨s, lam', x'', h0', hzero', hsum1', hsumx', rfl⟩
        have hsum_le :
            z0 ≤ s.sum (fun i => ((lam' i : Real) : EReal) * (μ'' i : EReal)) := by
          refine Finset.sum_le_sum ?_
          intro i hi
          by_cases hli : lam' i = 0
          · simp [hli]
          · have hpos : 0 < lam' i := lt_of_le_of_ne (h0' i) (Ne.symm hli)
            exact ereal_mul_le_mul_of_pos_left_general (t := lam' i) hpos (hle' i)
        have hsumμE :
            s.sum (fun i => ((lam' i : Real) : EReal) * (μ'' i : EReal)) = (μ : EReal) := by
          have hsum' :
              s.sum (fun i => ((lam' i : Real) : EReal) * (μ'' i : EReal)) =
                s.sum (fun i => ((lam' i * μ'' i : Real) : EReal)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            simp [EReal.coe_mul]
          have hsum'' :
              s.sum (fun i => ((lam' i * μ'' i : Real) : EReal)) =
                ((s.sum (fun i => lam' i * μ'' i) : ℝ) : EReal) := by
            exact (EReal.coe_finsetSum s (fun i => lam' i * μ'' i)).symm
          calc
            s.sum (fun i => ((lam' i : Real) : EReal) * (μ'' i : EReal))
                = ((s.sum (fun i => lam' i * μ'' i) : ℝ) : EReal) := hsum'.trans hsum''
            _ = (μ : EReal) := by simp [hsumμ']
        have hz_eq' : z = (μ : EReal) := by
          have hsum' :
              (∑ i, ((w i : Real) : EReal) * f (idx i) (x' i)) =
                ∑ i, ((w i * μ' i : Real) : EReal) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            have htop : f (idx i) (x' i) ≠ ⊤ := hnot_top i
            have hbot : f (idx i) (x' i) ≠ ⊥ := hnot_bot i
            have hcoe : (μ' i : EReal) = f (idx i) (x' i) := by
              simpa [μ'] using (EReal.coe_toReal htop hbot)
            calc
              ((w i : Real) : EReal) * f (idx i) (x' i)
                  = ((w i : Real) : EReal) * (μ' i : EReal) := by simp [hcoe]
              _ = ((w i * μ' i : Real) : EReal) := by simp [EReal.coe_mul]
          have hsum'' :
              (∑ i, ((w i * μ' i : Real) : EReal)) =
                ((∑ i, w i * μ' i : Real) : EReal) := by
            exact (EReal.coe_finsetSum Finset.univ (fun i => w i * μ' i)).symm
          calc
            z = ∑ i, ((w i : Real) : EReal) * f (idx i) (x' i) := hz
            _ = ((∑ i, w i * μ' i : Real) : EReal) := by exact hsum'.trans hsum''
            _ = (μ : EReal) := by simp [μ]
        have hz0_le : z0 ≤ (μ : EReal) := by
          simpa [hsumμE] using hsum_le
        refine ⟨z0, hz0mem, ?_⟩
        simpa [hz_eq'] using hz0_le
    -- Reduce a finset witness in `B0` to an affinely independent witness in `B1`.
    have B0_to_B1_exists_le :
        ∀ {z}, z ∈ B0 → ∃ z1, z1 ∈ B1 ∧ z1 ≤ z := by
      intro z hz
      by_cases hz_top : z = ⊤
      · obtain ⟨i0⟩ := hI
        let idx1 : Fin 1 → ι := fun _ => i0
        let x1 : Fin 1 → Fin n → Real := fun _ => x
        let w1 : Fin 1 → Real := fun _ => 1
        let z1 : EReal := ∑ j, ((w1 j : Real) : EReal) * f (idx1 j) (x1 j)
        have hw1 : w1 ∈ standardSimplex ℝ (Fin 1) := by
          refine ⟨?_, ?_⟩
          · intro j
            simp [w1]
          · simp [w1]
        have hwnz1 : ∀ j, w1 j ≠ 0 := by
          intro j
          simp [w1]
        have hx1 : x = ∑ j, w1 j • x1 j := by
          simp [x1, w1]
        have hAff1 : AffineIndependent ℝ x1 :=
          affineIndependent_of_subsingleton (k := ℝ) x1
        refine ⟨z1, ?_, ?_⟩
        · exact ⟨1, by simp, idx1, x1, w1, hw1, hwnz1, hx1, hAff1, rfl⟩
        · simp [hz_top]
      ·
        rcases hz with ⟨s, lam, x', h0, _hzero, hsum1, hsumx, hz_sum⟩
        rcases
            reindex_finset_weights_preserving_cost (f := f) (x := x) (z := z) (s := s) (lam := lam)
              (x' := x') h0 hsum1 hsumx hz_sum with
          ⟨k, idx, p, w, hw, hwnz, hxcomb, hz_sum'⟩
        let a : Fin k → Real := fun i => (f (idx i) (p i)).toReal
        have hnot_bot : ∀ i, f (idx i) (p i) ≠ ⊥ := by
          intro i
          exact (hf (idx i)).2.2 (p i) (by simp)
        have hnot_top : ∀ i, f (idx i) (p i) ≠ ⊤ := by
          intro i
          exact EReal.ne_top_of_pos_weighted_sum_ne_top Finset.univ w
            (fun j => f (idx j) (p j))
            (fun j _ => lt_of_le_of_ne (hw.1 j) (hwnz j).symm)
            (fun j _ => hnot_bot j) (by rwa [← hz_sum']) i (Finset.mem_univ i)
        rcases
            exists_affineIndependent_combination_obj_le (p := p) (w := w) (x := x)
              (a := a) hw hwnz hxcomb with
          ⟨m, hm, e, w', hw', hwnz', hx', hAff', hobj_le⟩
        let z1 : EReal :=
          ∑ j, ((w' j : Real) : EReal) * f (idx (e j)) (p (e j))
        have hz1_mem : z1 ∈ B1 := by
          exact ⟨m, hm, (fun j => idx (e j)), (fun j => p (e j)), w', hw', hwnz',
            hx', hAff', rfl⟩
        have hcoe : ∀ i, (a i : EReal) = f (idx i) (p i) := by
          intro i
          simpa [a] using (EReal.coe_toReal (hnot_top i) (hnot_bot i))
        have hz1_coe :
            z1 = ((∑ j, w' j * a (e j) : Real) : EReal) := by
          have hsum' :
              ∑ j, ((w' j : Real) : EReal) * f (idx (e j)) (p (e j)) =
                ∑ j, ((w' j * a (e j) : Real) : EReal) := by
            refine Finset.sum_congr rfl ?_
            intro j _hj
            have hcoe' : (a (e j) : EReal) = f (idx (e j)) (p (e j)) := hcoe (e j)
            calc
              ((w' j : Real) : EReal) * f (idx (e j)) (p (e j)) =
                  ((w' j : Real) : EReal) * (a (e j) : EReal) := by simp [hcoe']
              _ = ((w' j * a (e j) : Real) : EReal) := by simp [EReal.coe_mul]
          have hsum'' :
              ∑ j, ((w' j * a (e j) : Real) : EReal) =
                ((∑ j, w' j * a (e j) : Real) : EReal) := by
            exact
              (EReal.coe_finsetSum Finset.univ (fun j => w' j * a (e j))).symm
          simpa [z1] using hsum'.trans hsum''
        have hz_coe : z = ((∑ i, w i * a i : Real) : EReal) := by
          have hsum' :
              ∑ i, ((w i : Real) : EReal) * f (idx i) (p i) =
                ∑ i, ((w i * a i : Real) : EReal) := by
            refine Finset.sum_congr rfl ?_
            intro i _hi
            have hcoe' : (a i : EReal) = f (idx i) (p i) := hcoe i
            calc
              ((w i : Real) : EReal) * f (idx i) (p i) =
                  ((w i : Real) : EReal) * (a i : EReal) := by simp [hcoe']
              _ = ((w i * a i : Real) : EReal) := by simp [EReal.coe_mul]
          have hsum'' :
              ∑ i, ((w i * a i : Real) : EReal) =
                ((∑ i, w i * a i : Real) : EReal) := by
            exact (EReal.coe_finsetSum Finset.univ (fun i => w i * a i)).symm
          calc
            z = ∑ i, ((w i : Real) : EReal) * f (idx i) (p i) := hz_sum'
            _ = ((∑ i, w i * a i : Real) : EReal) := by exact hsum'.trans hsum''
        have hz1_le : z1 ≤ z := by
          have hobj_le' :
              ((∑ j, w' j * a (e j) : Real) : EReal) ≤
                ((∑ i, w i * a i : Real) : EReal) := by
            exact (EReal.coe_le_coe_iff).2 hobj_le
          simpa [hz1_coe, hz_coe] using hobj_le'
        exact ⟨z1, hz1_mem, hz1_le⟩
    have hconv :
        convexHullFunctionFamily f x = sInf B0 := by
      simpa [B0] using
        (convexHullFunctionFamily_eq_sInf_convexCombination (f := f) (hf := hf) (x := x))
    have hle : sInf B0 ≤ sInf B1 := by
      refine le_sInf ?_
      intro z hz
      rcases coalesce_B1_to_B0_le hz with ⟨z0, hz0, hz0le⟩
      exact le_trans (sInf_le hz0) hz0le
    have hge : sInf B1 ≤ sInf B0 := by
      refine le_sInf ?_
      intro z hz
      rcases B0_to_B1_exists_le hz with ⟨z1, hz1, hz1le⟩
      exact le_trans (sInf_le hz1) hz1le
    have hEq : sInf B0 = sInf B1 := le_antisymm hle hge
    calc
      convexHullFunctionFamily f x = sInf B0 := hconv
      _ = sInf B1 := hEq
  · have hEmpty : IsEmpty ι := not_nonempty_iff.mp hI
    have hcosts : { z : EReal |
        ∃ m : Nat, m ≤ n + 1 ∧
          ∃ (idx : Fin m → ι) (p : Fin m → Fin n → Real) (w : Fin m → Real),
            w ∈ standardSimplex ℝ (Fin m) ∧
              (∀ j, w j ≠ 0) ∧
              x = ∑ j, w j • p j ∧
              AffineIndependent ℝ p ∧
              z = ∑ j, ((w j : Real) : EReal) * f (idx j) (p j) } = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨m, _, idx, _, w, hw, _, _, _, _⟩
      cases m with
      | zero =>
          have hsum : ∑ j, w j = 1 := hw.2
          simp at hsum
      | succ m =>
          exact hEmpty.false (idx ⟨0, Nat.succ_pos m⟩)
    rw [hcosts, sInf_empty]
    exact convexHullFunctionFamily_eq_top_of_isEmpty hEmpty x

/-- For an empty family, there are no costs from positive-coefficient sums of at most
`n + 1` affinely independent points that represent a nonzero vector. -/
lemma affineIndependent_costs_eq_empty_of_isEmpty {n : Nat} {ι : Sort _}
    {fᵢ : ι → (Fin n → Real) → EReal}
    (hI : IsEmpty ι) {x : Fin n → Real} (hx : x ≠ 0) :
    { z : EReal |
      ∃ m : Nat, m ≤ n + 1 ∧
        ∃ (idx : Fin m → ι) (x' : Fin m → Fin n → Real) (c : Fin m → Real),
          (∀ j, 0 < c j) ∧
            x = ∑ j, c j • x' j ∧
            AffineIndependent ℝ x' ∧
            z = ∑ j, ((c j : Real) : EReal) * fᵢ (idx j) (x' j) } = (∅ : Set EReal) := by
  classical
  ext z
  constructor
  · rintro ⟨m, _hm, idx, x', c, _hcpos, hxsum, _hlin, _hz⟩
    cases m with
    | zero =>
        have hx0 : x = 0 := by simpa using hxsum
        exact (hx hx0).elim
    | succ m =>
        let j : Fin (Nat.succ m) := ⟨0, Nat.succ_pos _⟩
        exact hI.false (idx j)
  · intro hz
    cases hz

/-- The positive right scalar multiple of the convex hull of a family of proper convex
functions on ℝⁿ is the infimum of scaled costs over at most `n + 1` affinely independent
points with nonzero simplex weights. The same positive scalar scales the barycenter and cost. -/
lemma rightScalarMultiple_convexHullFamily_eq_sInf_scaled
    {n : Nat} {ι : Type*} {fᵢ : ι → (Fin n → Real) → EReal}
    (hf : ∀ i, ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) (fᵢ i))
    {lam : Real} (hlam : 0 < lam) (x : Fin n → Real) :
    rightScalarMultiple (convexHullFunctionFamily fᵢ) lam x =
      sInf { z : EReal |
        ∃ m : Nat, m ≤ n + 1 ∧
          ∃ (idx : Fin m → ι) (p : Fin m → Fin n → Real) (w : Fin m → Real),
            w ∈ standardSimplex ℝ (Fin m) ∧
              (∀ j, w j ≠ 0) ∧
              x = ∑ j, (lam * w j) • p j ∧
              AffineIndependent ℝ p ∧
              z = ∑ j, ((lam * w j : Real) : EReal) * fᵢ (idx j) (p j) } := by
  classical
  let g := convexHullFunctionFamily fᵢ
  have hconv :
      ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) g := by
    simpa [g] using (convexHullFunctionFamily_greatest_convex_minorant (f := fᵢ)).1
  have hpos :
      rightScalarMultiple g lam x = (lam : EReal) * g (lam⁻¹ • x) :=
    rightScalarMultiple_pos (f := g) hconv hlam x
  let B : Set EReal :=
    { z : EReal |
      ∃ m : Nat, m ≤ n + 1 ∧
        ∃ (idx : Fin m → ι) (p : Fin m → Fin n → Real) (w : Fin m → Real),
          w ∈ standardSimplex ℝ (Fin m) ∧
            (∀ j, w j ≠ 0) ∧
            lam⁻¹ • x = (∑ i, w i • p i) ∧
            AffineIndependent ℝ p ∧
            z = ∑ j, ((w j : Real) : EReal) * fᵢ (idx j) (p j) }
  have hB : g (lam⁻¹ • x) = sInf B :=
    ReasLib.Analysis.Convex.convexHullFunctionFamily_eq_sInf_affineIndependent hf (lam⁻¹ • x)
  have hmap :
      (lam : EReal) * sInf B = sInf ((fun z : EReal => (lam : EReal) * z) '' B) := by
    have hmap' :
        (lam : EReal) * sInf B = ⨅ z ∈ B, (lam : EReal) * z := by
      simpa only [EReal.mulPosOrderIso_apply] using
        (OrderIso.map_sInf (EReal.mulPosOrderIso lam hlam) B)
    have hmap'' :
        sInf ((fun z : EReal => (lam : EReal) * z) '' B) = ⨅ z ∈ B, (lam : EReal) * z := by
      simpa using (sInf_image (s := B) (f := fun z : EReal => (lam : EReal) * z))
    exact hmap'.trans hmap''.symm
  let C : Set EReal :=
    { z : EReal |
      ∃ m : Nat, m ≤ n + 1 ∧
        ∃ (idx : Fin m → ι) (p : Fin m → Fin n → Real) (w : Fin m → Real),
          w ∈ standardSimplex ℝ (Fin m) ∧
            (∀ j, w j ≠ 0) ∧
            x = ∑ j, (lam * w j) • p j ∧
            AffineIndependent ℝ p ∧
            z = ∑ j, ((lam * w j : Real) : EReal) * fᵢ (idx j) (p j) }
  have hC : ((fun z : EReal => (lam : EReal) * z) '' B) = C := by
    ext z
    constructor
    · rintro ⟨z0, hz0, rfl⟩
      rcases hz0 with ⟨m, hm, idx, p, w, hw, hwnz, hxcomb, haff, hz0⟩
      refine ⟨m, hm, idx, p, w, hw, hwnz, ?_, haff, ?_⟩
      ·
        have hx1 : x = lam • (lam⁻¹ • x) := by
          have hlam_ne : lam ≠ 0 := ne_of_gt hlam
          calc
            x = (1 : Real) • x := by simp
            _ = (lam * lam⁻¹) • x := by simp [hlam_ne]
            _ = lam • (lam⁻¹ • x) := by simp [smul_smul]
        have hx2 : lam • (lam⁻¹ • x) = ∑ j, (lam * w j) • p j := by
          calc
            lam • (lam⁻¹ • x) = lam • (∑ i, w i • p i) := by
              simp [hxcomb]
            _ = ∑ j, (lam * w j) • p j := by
              simp [Finset.smul_sum, smul_smul]
        exact hx1.trans hx2
      ·
        calc
          (lam : EReal) * z0 =
              (lam : EReal) * ∑ j, ((w j : Real) : EReal) * fᵢ (idx j) (p j) := by
                simp [hz0]
          _ = ∑ j, (lam : EReal) * (((w j : Real) : EReal) * fᵢ (idx j) (p j)) := by
                have hlam_nonneg : (0 : EReal) ≤ (lam : EReal) := by
                  exact_mod_cast (le_of_lt hlam)
                have hlam_ne_top : (lam : EReal) ≠ ⊤ := by simp
                simpa using
                  (EReal.mul_finset_sum_of_nonneg_of_ne_top (lam : EReal)
                    hlam_nonneg hlam_ne_top Finset.univ
                    (fun j : Fin m => ((w j : Real) : EReal) * fᵢ (idx j) (p j)))
          _ = ∑ j, ((lam * w j : Real) : EReal) * fᵢ (idx j) (p j) := by
                simp [mul_assoc, EReal.coe_mul]
    · rintro ⟨m, hm, idx, p, w, hw, hwnz, hxsum, haff, hz⟩
      refine ⟨∑ j, ((w j : Real) : EReal) * fᵢ (idx j) (p j), ?_, ?_⟩
      ·
        refine ⟨m, hm, idx, p, w, hw, hwnz, ?_, haff, rfl⟩
        have hx1 : lam⁻¹ • x = ∑ j, w j • p j := by
          have hlam_ne : lam ≠ 0 := ne_of_gt hlam
          have hx2 : lam⁻¹ • x = lam⁻¹ • ∑ j, (lam * w j) • p j := by
            simp [hxsum]
          calc
            lam⁻¹ • x = lam⁻¹ • ∑ j, (lam * w j) • p j := hx2
            _ = ∑ j, (lam⁻¹ * (lam * w j)) • p j := by
                  simp [Finset.smul_sum, smul_smul, mul_comm, mul_assoc]
            _ = ∑ j, w j • p j := by
                  simp [hlam_ne]
        simpa using hx1
      ·
        calc
          (lam : EReal) * ∑ j, ((w j : Real) : EReal) * fᵢ (idx j) (p j) =
              ∑ j, (lam : EReal) * (((w j : Real) : EReal) * fᵢ (idx j) (p j)) := by
                have hlam_nonneg : (0 : EReal) ≤ (lam : EReal) := by
                  exact_mod_cast (le_of_lt hlam)
                have hlam_ne_top : (lam : EReal) ≠ ⊤ := by simp
                simpa using
                  (EReal.mul_finset_sum_of_nonneg_of_ne_top (lam : EReal)
                    hlam_nonneg hlam_ne_top Finset.univ
                    (fun j : Fin m => ((w j : Real) : EReal) * fᵢ (idx j) (p j)))
          _ = ∑ j, ((lam * w j : Real) : EReal) * fᵢ (idx j) (p j) := by
                simp [mul_assoc, EReal.coe_mul]
          _ = z := by simp [hz]
  calc
    rightScalarMultiple g lam x = (lam : EReal) * g (lam⁻¹ • x) := hpos
    _ = (lam : EReal) * sInf B := by simp [hB]
    _ = sInf ((fun z : EReal => (lam : EReal) * z) '' B) := hmap
    _ = sInf C := by simp [hC]

/-- Reparameterize the infimum over positive right scalar multiples into explicit data. -/
private lemma sInf_pos_rightScalarMultiple_eq_sInf_scaled
    {n : Nat} {ι : Type*} {fᵢ : ι → (Fin n → Real) → EReal}
    (hf : ∀ i, ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) (fᵢ i))
    (x : Fin n → Real) :
    sInf { z : EReal | ∃ lam : Real, 0 < lam ∧
      z = rightScalarMultiple (convexHullFunctionFamily fᵢ) lam x } =
      sInf { z : EReal |
        ∃ lam : Real, 0 < lam ∧
          ∃ m : Nat, m ≤ n + 1 ∧
            ∃ (idx : Fin m → ι) (p : Fin m → Fin n → Real) (w : Fin m → Real),
              w ∈ standardSimplex ℝ (Fin m) ∧
                (∀ j, w j ≠ 0) ∧
                x = ∑ j, (lam * w j) • p j ∧
                AffineIndependent ℝ p ∧
                z = ∑ j, ((lam * w j : Real) : EReal) * fᵢ (idx j) (p j) } := by
  classical
  let g := convexHullFunctionFamily fᵢ
  let B : {lam : Real // 0 < lam} → Set EReal := fun lam =>
    { z : EReal |
      ∃ m : Nat, m ≤ n + 1 ∧
        ∃ (idx : Fin m → ι) (p : Fin m → Fin n → Real) (w : Fin m → Real),
          w ∈ standardSimplex ℝ (Fin m) ∧
            (∀ j, w j ≠ 0) ∧
            x = ∑ j, (lam.1 * w j) • p j ∧
            AffineIndependent ℝ p ∧
            z = ∑ j, ((lam.1 * w j : Real) : EReal) * fᵢ (idx j) (p j) }
  have hset :
      { z : EReal |
        ∃ lam : Real, 0 < lam ∧ z = rightScalarMultiple g lam x } =
        Set.range (fun lam : {lam : Real // 0 < lam} =>
          rightScalarMultiple g lam.1 x) := by
    ext z
    constructor
    · rintro ⟨lam, hlam, rfl⟩
      exact ⟨⟨lam, hlam⟩, rfl⟩
    · rintro ⟨lam, rfl⟩
      exact ⟨lam.1, lam.2, rfl⟩
  have hB : ∀ lam : {lam : Real // 0 < lam}, rightScalarMultiple g lam.1 x = sInf (B lam) := by
    intro lam
    simpa [g, B] using
      (rightScalarMultiple_convexHullFamily_eq_sInf_scaled
        (fᵢ := fᵢ) (hf := hf) (lam := lam.1) (hlam := lam.2) (x := x))
  have hS :
      sInf { z : EReal |
        ∃ lam : Real, 0 < lam ∧ z = rightScalarMultiple g lam x } =
          ⨅ lam : {lam : Real // 0 < lam}, sInf (B lam) := by
    calc
      sInf { z : EReal |
        ∃ lam : Real, 0 < lam ∧ z = rightScalarMultiple g lam x } =
          sInf (Set.range (fun lam : {lam : Real // 0 < lam} =>
            rightScalarMultiple g lam.1 x)) := by
              simp [hset]
      _ = ⨅ lam : {lam : Real // 0 < lam}, rightScalarMultiple g lam.1 x := by
            simpa using
              (sInf_range (f := fun lam : {lam : Real // 0 < lam} =>
                rightScalarMultiple g lam.1 x))
      _ = ⨅ lam : {lam : Real // 0 < lam}, sInf (B lam) := by
            refine iInf_congr ?_
            intro lam
            exact hB lam
  have hflat :
      (⨅ lam : {lam : Real // 0 < lam}, sInf (B lam)) =
        sInf {z : EReal | ∃ lam : {lam : Real // 0 < lam}, z ∈ B lam} := by
    calc
      _ = sInf (⋃ lam, B lam) := (sSup_iUnion (β := ERealᵒᵈ) B).symm
      _ = _ := congrArg sInf (Set.ext fun _ => Set.mem_iUnion)
  have hBset :
      {z : EReal | ∃ lam : {lam : Real // 0 < lam}, z ∈ B lam} =
        { z : EReal |
          ∃ lam : Real, 0 < lam ∧
            ∃ m : Nat, m ≤ n + 1 ∧
              ∃ (idx : Fin m → ι) (p : Fin m → Fin n → Real) (w : Fin m → Real),
                w ∈ standardSimplex ℝ (Fin m) ∧
                  (∀ j, w j ≠ 0) ∧
                  x = ∑ j, (lam * w j) • p j ∧
                  AffineIndependent ℝ p ∧
                  z = ∑ j, ((lam * w j : Real) : EReal) * fᵢ (idx j) (p j) } := by
    ext z
    constructor
    · rintro ⟨lam, hz⟩
      rcases hz with ⟨m, hm, idx, p, w, hw, hwnz, hxsum, haff, hz⟩
      exact ⟨lam.1, lam.2, m, hm, idx, p, w, hw, hwnz, hxsum, haff, hz⟩
    · rintro ⟨lam, hlam, m, hm, idx, p, w, hw, hwnz, hxsum, haff, hz⟩
      exact ⟨⟨lam, hlam⟩, ⟨m, hm, idx, p, w, hw, hwnz, hxsum, haff, hz⟩⟩
  calc
    sInf { z : EReal |
        ∃ lam : Real, 0 < lam ∧ z = rightScalarMultiple g lam x } =
        ⨅ lam : {lam : Real // 0 < lam}, sInf (B lam) := hS
    _ = sInf {z : EReal | ∃ lam : {lam : Real // 0 < lam}, z ∈ B lam} := hflat
    _ = sInf { z : EReal |
        ∃ lam : Real, 0 < lam ∧
          ∃ m : Nat, m ≤ n + 1 ∧
            ∃ (idx : Fin m → ι) (p : Fin m → Fin n → Real) (w : Fin m → Real),
              w ∈ standardSimplex ℝ (Fin m) ∧
                (∀ j, w j ≠ 0) ∧
                x = ∑ j, (lam * w j) • p j ∧
                AffineIndependent ℝ p ∧
                z = ∑ j, ((lam * w j : Real) : EReal) * fᵢ (idx j) (p j) } := by
        exact congrArg sInf hBset

/-- Replace scaled convex weights by strictly positive coefficients. -/
private lemma sInf_scaledConvexCosts_eq_sInf_positiveCosts
    {n : Nat} {ι : Type*} {fᵢ : ι → (Fin n → Real) → EReal}
    {x : Fin n → Real} (hx : x ≠ 0) :
    sInf { z : EReal |
      ∃ lam : Real, 0 < lam ∧
        ∃ m : Nat, m ≤ n + 1 ∧
          ∃ (idx : Fin m → ι) (p : Fin m → Fin n → Real) (w : Fin m → Real),
            w ∈ standardSimplex ℝ (Fin m) ∧
              (∀ j, w j ≠ 0) ∧
              x = ∑ j, (lam * w j) • p j ∧
              AffineIndependent ℝ p ∧
              z = ∑ j, ((lam * w j : Real) : EReal) * fᵢ (idx j) (p j) } =
      sInf { z : EReal |
        ∃ m : Nat, m ≤ n + 1 ∧
          ∃ (idx : Fin m → ι) (p : Fin m → Fin n → Real) (c : Fin m → Real),
            (∀ j, 0 < c j) ∧
              x = ∑ j, c j • p j ∧
              AffineIndependent ℝ p ∧
              z = ∑ j, ((c j : Real) : EReal) * fᵢ (idx j) (p j) } := by
  classical
  let S1 : Set EReal :=
    { z : EReal |
      ∃ lam : Real, 0 < lam ∧
        ∃ m : Nat, m ≤ n + 1 ∧
          ∃ (idx : Fin m → ι) (p : Fin m → Fin n → Real) (w : Fin m → Real),
            w ∈ standardSimplex ℝ (Fin m) ∧
              (∀ j, w j ≠ 0) ∧
              x = ∑ j, (lam * w j) • p j ∧
              AffineIndependent ℝ p ∧
              z = ∑ j, ((lam * w j : Real) : EReal) * fᵢ (idx j) (p j) }
  let S2 : Set EReal :=
    { z : EReal |
      ∃ m : Nat, m ≤ n + 1 ∧
        ∃ (idx : Fin m → ι) (p : Fin m → Fin n → Real) (c : Fin m → Real),
          (∀ j, 0 < c j) ∧
            x = ∑ j, c j • p j ∧
            AffineIndependent ℝ p ∧
            z = ∑ j, ((c j : Real) : EReal) * fᵢ (idx j) (p j) }
  have hset : S1 = S2 := by
    ext z
    constructor
    · rintro ⟨lam, hlam, m, hm, idx, p, w, hw, hwnz, hxsum, haff, hz⟩
      let c : Fin m → Real := fun j => lam * w j
      have hwpos : ∀ j, 0 < w j := by
        intro j
        have hw0 : 0 ≤ w j := (hw.1 j)
        have hne : (0 : Real) ≠ w j := by
          simpa [eq_comm] using (hwnz j)
        exact lt_of_le_of_ne hw0 hne
      have hcpos : ∀ j, 0 < c j := by
        intro j
        exact mul_pos hlam (hwpos j)
      refine ⟨m, hm, idx, p, c, hcpos, ?_, haff, ?_⟩
      · simpa [c] using hxsum
      · simpa [c] using hz
    · rintro ⟨m, hm, idx, p, c, hcpos, hxsum, haff, hz⟩
      have hm0 : m ≠ 0 := by
        intro hm0
        subst hm0
        have hx0 : x = 0 := by
          simpa using hxsum
        exact (hx hx0).elim
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
        exact ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
      have hpos : 0 < ∑ j : Fin m, c j := by
        have hpos' : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 < c j := by
          intro j _hj
          exact hcpos j
        have hsum_pos :
            0 < ∑ j ∈ (Finset.univ : Finset (Fin m)), c j := Finset.sum_pos hpos' hne
        simpa using hsum_pos
      obtain ⟨lam, hlam, w, hw, hmul⟩ :=
        exists_pos_mul_stdSimplex_of_sum_pos c (fun j => (hcpos j).le) hpos
      have hwnz : ∀ j, w j ≠ 0 := by
        intro j hj
        have hc0 : c j = 0 := by simpa [hj] using (hmul j).symm
        exact (hcpos j).ne' hc0
      exact ⟨lam, hlam, m, hm, idx, p, w, hw, hwnz,
        by simpa only [hmul] using hxsum, haff, by simpa only [hmul] using hz⟩
  exact congrArg sInf hset

/-- At each nonzero vector in ℝⁿ, the positively homogeneous hull of the convex hull
of a family of proper convex functions is the infimum of weighted costs over strictly positive
linear combinations of at most `n + 1` affinely independent points. Function labels can repeat,
and the formula also holds for an empty family. -/
theorem posHomGen_convexHullFamily_eq_sInf_affineIndependent
    {n : Nat} {ι : Type _} {fᵢ : ι → (Fin n → Real) → EReal}
    (hf : ∀ i, ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) (fᵢ i)) :
    ∀ x : Fin n → Real,
      x ≠ 0 →
        positivelyHomogeneousConvexFunctionGenerated (convexHullFunctionFamily fᵢ) x =
          sInf { z : EReal |
            ∃ m : Nat, m ≤ n + 1 ∧
              ∃ (idx : Fin m → ι) (x' : Fin m → Fin n → Real) (c : Fin m → Real),
                (∀ j, 0 < c j) ∧
                  x = ∑ j, c j • x' j ∧
                  AffineIndependent ℝ x' ∧
                  z = ∑ j, ((c j : Real) : EReal) * fᵢ (idx j) (x' j) } := by
  classical
  intro x hx
  by_cases hI : Nonempty ι
  ·
    have hmain :=
      ReasLib.Analysis.Convex.posHomGen_convexHullFamily_eq_sInf_pos_rightScalarMultiple (hf := hf) (hI := hI) x hx
    refine hmain.trans ?_
    -- Reparameterize the positive scalar / convex-combination formula to positive coefficients.
    have hstep1 :=
      sInf_pos_rightScalarMultiple_eq_sInf_scaled (hf := hf) (x := x)
    have hstep2 :=
      sInf_scaledConvexCosts_eq_sInf_positiveCosts (fᵢ := fᵢ) (x := x) hx
    have hpos :
        sInf { z : EReal | ∃ lam : Real, 0 < lam ∧
          z = rightScalarMultiple (convexHullFunctionFamily fᵢ) lam x } =
          sInf { z : EReal |
            ∃ m : Nat, m ≤ n + 1 ∧
              ∃ (idx : Fin m → ι) (p : Fin m → Fin n → Real) (c : Fin m → Real),
                (∀ j, 0 < c j) ∧
                  x = ∑ j, c j • p j ∧
                  AffineIndependent ℝ p ∧
                  z = ∑ j, ((c j : Real) : EReal) * fᵢ (idx j) (p j) } := by
      simpa using hstep1.trans hstep2
    exact hpos
  ·
    -- Empty index set: the right-hand side is empty for `x ≠ 0`, and the left-hand side is `⊤`.
    have hEmpty : IsEmpty ι := not_nonempty_iff.mp hI
    have htop := ReasLib.Analysis.Convex.posHomGen_convexHullFamily_eq_top_of_isEmpty (fᵢ := fᵢ) hEmpty x hx
    have hset :
        { z : EReal |
          ∃ m : Nat, m ≤ n + 1 ∧
            ∃ (idx : Fin m → ι) (x' : Fin m → Fin n → Real) (c : Fin m → Real),
              (∀ j, 0 < c j) ∧
                x = ∑ j, c j • x' j ∧
                AffineIndependent ℝ x' ∧
                z = ∑ j, ((c j : Real) : EReal) * fᵢ (idx j) (x' j) } = (∅ : Set EReal) :=
      ReasLib.Analysis.Convex.affineIndependent_costs_eq_empty_of_isEmpty hEmpty hx
    calc
      positivelyHomogeneousConvexFunctionGenerated (convexHullFunctionFamily fᵢ) x = (⊤ : EReal) :=
        htop
      _ = sInf { z : EReal |
          ∃ m : Nat, m ≤ n + 1 ∧
            ∃ (idx : Fin m → ι) (x' : Fin m → Fin n → Real) (c : Fin m → Real),
              (∀ j, 0 < c j) ∧
                x = ∑ j, c j • x' j ∧
                AffineIndependent ℝ x' ∧
                z = ∑ j, ((c j : Real) : EReal) * fᵢ (idx j) (x' j) } := by
        symm
        simp [hset]

/-- Pad a convex combination by one zero-weight entry. -/
private lemma pad_convexCombination_succ {n m : Nat}
    {x' : Fin m → Fin n → Real} {w : Fin m → Real}
    (hw : w ∈ standardSimplex ℝ (Fin m)) (x0 : Fin n → Real) :
    (Fin.cons (n := m) (α := fun _ => Real) 0 w) ∈ standardSimplex ℝ (Fin (m + 1)) ∧
      (∑ i, (Fin.cons (n := m) (α := fun _ => Real) 0 w) i • (Fin.cons (n := m) (α := fun _ => Fin n → Real) x0 x') i) =
        (∑ i, w i • x' i) := by
  rcases hw with ⟨hw_nonneg, hw_sum⟩
  have hnonneg :
      ∀ i, 0 ≤ (Fin.cons (n := m) (α := fun _ => Real) 0 w) i := by
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa using hw_nonneg i
  have hsum : ∑ i, (Fin.cons (n := m) (α := fun _ => Real) 0 w) i = 1 := by
    calc
      ∑ i, (Fin.cons (n := m) (α := fun _ => Real) 0 w) i
          = (Fin.cons (n := m) (α := fun _ => Real) 0 w) 0 +
              ∑ i : Fin m, (Fin.cons (n := m) (α := fun _ => Real) 0 w) i.succ := by
              simp
      _ = 0 + ∑ i, w i := by simp
      _ = 1 := by simp [hw_sum]
  refine ⟨⟨hnonneg, hsum⟩, ?_⟩
  calc
    _ = (Fin.cons (n := m) (α := fun _ => Real) 0 w) 0 •
          (Fin.cons (n := m) (α := fun _ => Fin n → Real) x0 x') 0 +
          ∑ i : Fin m, (Fin.cons (n := m) (α := fun _ => Real) 0 w) i.succ •
            (Fin.cons (n := m) (α := fun _ => Fin n → Real) x0 x') i.succ := by
          simpa using
            (Fin.sum_univ_succ (f := fun i =>
              (Fin.cons (n := m) (α := fun _ => Real) 0 w) i •
                (Fin.cons (n := m) (α := fun _ => Fin n → Real) x0 x') i))
    _ = 0 + ∑ i, w i • x' i := by simp
    _ = ∑ i, w i • x' i := by simp

/-- Padding by a zero weight leaves the objective sum unchanged. -/
private lemma pad_objective_sum_succ {n m : Nat} {f : (Fin n → Real) → EReal}
    {x0 : Fin n → Real} {x' : Fin m → Fin n → Real} {w : Fin m → Real} :
    ∑ i, ((Fin.cons (n := m) (α := fun _ => Real) 0 w i : Real) : EReal) *
        f (Fin.cons (n := m) (α := fun _ => Fin n → Real) x0 x' i) =
      ∑ i, ((w i : Real) : EReal) * f (x' i) := by
  calc
    ∑ i, ((Fin.cons (n := m) (α := fun _ => Real) 0 w i : Real) : EReal) *
        f (Fin.cons (n := m) (α := fun _ => Fin n → Real) x0 x' i) =
        ((Fin.cons (n := m) (α := fun _ => Real) 0 w 0 : Real) : EReal) *
            f (Fin.cons (n := m) (α := fun _ => Fin n → Real) x0 x' 0) +
          ∑ i : Fin m,
              ((Fin.cons (n := m) (α := fun _ => Real) 0 w i.succ : Real) : EReal) *
                f (Fin.cons (n := m) (α := fun _ => Fin n → Real) x0 x' i.succ) := by
            simpa using
              (Fin.sum_univ_succ (f := fun i =>
                ((Fin.cons (n := m) (α := fun _ => Real) 0 w i : Real) : EReal) *
                  f (Fin.cons (n := m) (α := fun _ => Fin n → Real) x0 x' i)))
    _ = 0 + ∑ i, ((w i : Real) : EReal) * f (x' i) := by simp
    _ = ∑ i, ((w i : Real) : EReal) * f (x' i) := by simp

/-- Pad a convex combination to length `n + 1`, preserving the weighted sum. -/
private lemma pad_convexCombination_to_fin_add_one {n m : Nat} {f : (Fin n → Real) → EReal}
    (hm : m ≤ n + 1) {x' : Fin m → Fin n → Real} {w : Fin m → Real}
    (hw : w ∈ standardSimplex ℝ (Fin m)) :
    ∃ x'' : Fin (n + 1) → Fin n → Real, ∃ w'' : Fin (n + 1) → Real,
      w'' ∈ standardSimplex ℝ (Fin (n + 1)) ∧
        (∑ i, w'' i • x'' i) = (∑ i, w i • x' i) ∧
        (∑ i, ((w'' i : Real) : EReal) * f (x'' i) =
          ∑ i, ((w i : Real) : EReal) * f (x' i)) := by
  classical
  let k : Nat := n + 1 - m
  let P (r : Nat) : Prop :=
    ∃ x'' : Fin r → Fin n → Real, ∃ w'' : Fin r → Real,
        w'' ∈ standardSimplex ℝ (Fin r) ∧
          (∑ i, w'' i • x'' i) = (∑ i, w i • x' i) ∧
          (∑ i, ((w'' i : Real) : EReal) * f (x'' i) =
            ∑ i, ((w i : Real) : EReal) * f (x' i))
  have hpad : ∀ k, P (m + k) := by
    intro k
    induction k with
    | zero =>
        refine ⟨x', w, ?_, ?_, ?_⟩
        · simpa using hw
        · simp
        · simp
    | succ k ih =>
        rcases ih with ⟨xk, wk, hwk, hxk, hzk⟩
        have hpad' :=
          pad_convexCombination_succ (n := n) (m := m + k) (x' := xk) (w := wk) hwk (x0 := 0)
        rcases hpad' with ⟨hwk', hxk'⟩
        refine ⟨Fin.cons (n := m + k) (α := fun _ => Fin n → Real) 0 xk,
          Fin.cons (n := m + k) (α := fun _ => Real) 0 wk, hwk', ?_, ?_⟩
        ·
          simpa [Nat.add_assoc] using! hxk'.trans hxk
        ·
          have hpadz :
              ∑ i, ((Fin.cons (n := m + k) (α := fun _ => Real) 0 wk i : Real) : EReal) *
                  f (Fin.cons (n := m + k) (α := fun _ => Fin n → Real) 0 xk i) =
                ∑ i, ((wk i : Real) : EReal) * f (xk i) := by
            simpa using (pad_objective_sum_succ (f := f) (x0 := 0) (x' := xk) (w := wk))
          simpa [Nat.add_assoc] using! hpadz.trans hzk
  have hk : m + k = n + 1 := by
    dsimp [k]
    exact Nat.add_sub_of_le hm
  exact (congrArg P hk).mp (hpad k)

/-- Replacing zero-weight points by a positively weighted point preserves the vector
sum and makes every function value real when the original cost is below `⊤` and the
function avoids `⊥`. -/
private lemma replace_zero_weight_points_of_cost_ne_top {n m : Nat}
    {f : (Fin n → Real) → EReal} (h_not_bot : ∀ x, f x ≠ (⊥ : EReal))
    {x' : Fin m → Fin n → Real} {w : Fin m → Real} {x : Fin n → Real} {z : EReal}
    (hw_nonneg : ∀ i, 0 ≤ w i) (hpos_exists : ∃ i, 0 < w i) (hx : x = (∑ i, w i • x' i))
    (hz : z = ∑ i, ((w i : Real) : EReal) * f (x' i)) (hz_top : z ≠ ⊤) :
    ∃ x'' : Fin m → Fin n → Real,
      x = (∑ i, w i • x'' i) ∧
      (∀ i, f (x'' i) ≠ ⊤) ∧
      z = ((∑ i, w i * (f (x'' i)).toReal : Real) : EReal) := by
  classical
  let support := Finset.univ.filter (fun i => 0 < w i)
  have hs : (∑ i ∈ support, (w i : EReal) * f (x' i)) ≠ ⊤ := by
    have hsum : (∑ i ∈ support, (w i : EReal) * f (x' i)) =
        ∑ i, (w i : EReal) * f (x' i) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hwi : w i = 0 := le_antisymm (le_of_not_gt (by simpa [support] using hi)) (hw_nonneg i)
      simp [hwi]
    rw [hsum, ← hz]
    exact hz_top
  have hnot_top_pos : ∀ i, 0 < w i → f (x' i) ≠ ⊤ := by
    intro i hi
    exact EReal.ne_top_of_pos_weighted_sum_ne_top support w (fun j => f (x' j))
      (fun j hj => (Finset.mem_filter.mp hj).2) (fun j _ => h_not_bot (x' j)) hs i
      (by simp [support, hi])
  obtain ⟨i0, hi0pos⟩ := hpos_exists
  have hi0top : f (x' i0) ≠ ⊤ := hnot_top_pos i0 hi0pos
  let x'' : Fin m → Fin n → Real := fun i => if w i = 0 then x' i0 else x' i
  have hsumx' :
      ∑ i, w i • x'' i = ∑ i, w i • x' i := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    by_cases hwi : w i = 0
    · simp [x'', hwi]
    · simp [x'', hwi]
  have hx' : x = (∑ i, w i • x'' i) := by
    have hx_sum : x = ∑ i, w i • x' i := by
      simpa using hx
    calc
      x = ∑ i, w i • x' i := hx_sum
      _ = ∑ i, w i • x'' i := by symm; exact hsumx'
      _ = (∑ i, w i • x'' i) := by simp
  have hnot_top : ∀ i, f (x'' i) ≠ ⊤ := by
    intro i
    by_cases hwi : w i = 0
    · simp [x'', hwi, hi0top]
    · have hpos : 0 < w i := lt_of_le_of_ne (hw_nonneg i) (Ne.symm hwi)
      have hnot : f (x' i) ≠ ⊤ := hnot_top_pos i hpos
      simp [x'', hwi, hnot]
  have hsum_x'' :
      ∑ i, ((w i : Real) : EReal) * f (x'' i) =
        ∑ i, ((w i : Real) : EReal) * f (x' i) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    by_cases hwi : w i = 0
    · simp [x'', hwi]
    · simp [x'', hwi]
  have hz' : z = ∑ i, ((w i : Real) : EReal) * f (x'' i) := by
    calc
      z = ∑ i, ((w i : Real) : EReal) * f (x' i) := hz
      _ = ∑ i, ((w i : Real) : EReal) * f (x'' i) := by symm; exact hsum_x''
  let a : Fin m → Real := fun i => (f (x'' i)).toReal
  have hsum' :
      ∑ i, ((w i : Real) : EReal) * f (x'' i) =
        ∑ i, ((w i * a i : Real) : EReal) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have htop : f (x'' i) ≠ ⊤ := hnot_top i
    have hbot : f (x'' i) ≠ ⊥ := h_not_bot (x'' i)
    have hcoe : (a i : EReal) = f (x'' i) := by
      simpa [a] using (EReal.coe_toReal htop hbot)
    calc
      ((w i : Real) : EReal) * f (x'' i)
          = ((w i : Real) : EReal) * (a i : EReal) := by simp [hcoe]
      _ = ((w i * a i : Real) : EReal) := by simp [EReal.coe_mul]
  have hsum'' :
      ∑ i, ((w i * a i : Real) : EReal) =
        ((∑ i, w i * a i : Real) : EReal) := by
    exact (EReal.coe_finsetSum Finset.univ (fun i => w i * a i)).symm
  refine ⟨x'', hx', hnot_top, ?_⟩
  calc
    z = ∑ i, ((w i : Real) : EReal) * f (x'' i) := hz'
    _ = ((∑ i, w i * a i : Real) : EReal) := by exact hsum'.trans hsum''

/-- A simplex-weighted cost below `⊤` admits a representation with all function
values real when the function avoids `⊥`. -/
private lemma toReal_objective_of_sum_ne_top_for_weights {n m : Nat}
    {f : (Fin n → Real) → EReal} (h_not_bot : ∀ x, f x ≠ (⊥ : EReal))
    {x' : Fin m → Fin n → Real} {w : Fin m → Real} {x : Fin n → Real} {z : EReal}
    (hw : w ∈ standardSimplex ℝ (Fin m)) (hx : x = (∑ i, w i • x' i))
    (hz : z = ∑ i, ((w i : Real) : EReal) * f (x' i)) (hz_top : z ≠ ⊤) :
    ∃ x'' : Fin m → Fin n → Real,
      x = (∑ i, w i • x'' i) ∧
      (∀ i, f (x'' i) ≠ ⊤) ∧
      z = ((∑ i, w i * (f (x'' i)).toReal : Real) : EReal) := by
  obtain ⟨hw_nonneg, hw_sum⟩ := hw
  have hpos : ∃ i, 0 < w i := by
    by_contra h
    have hzero : ∀ i, w i = 0 := fun i =>
      le_antisymm (le_of_not_gt (not_exists.mp h i)) (hw_nonneg i)
    apply (zero_ne_one : (0 : ℝ) ≠ 1)
    simpa only [hzero, Finset.sum_const_zero] using hw_sum
  exact replace_zero_weight_points_of_cost_ne_top h_not_bot hw_nonneg hpos hx hz hz_top

/-- For a function avoiding `⊥`, a nonnegative weighted sum representing a nonzero vector
and having cost below `⊤` can use only points with real function values. The coefficients,
represented vector, and cost are preserved, and the cost is the coercion of a real sum. -/
lemma exists_finite_points_of_nonneg_cost_ne_top {n m : Nat}
    {f : (Fin n → Real) → EReal} (h_not_bot : ∀ x, f x ≠ (⊥ : EReal))
    {x' : Fin m → Fin n → Real} {c : Fin m → Real} {x : Fin n → Real} {z : EReal}
    (hc : ∀ i, 0 ≤ c i) (hx : x = ∑ i, c i • x' i) (hx_ne : x ≠ 0)
    (hz : z = ∑ i, ((c i : Real) : EReal) * f (x' i)) (hz_top : z ≠ ⊤) :
    ∃ x'' : Fin m → Fin n → Real,
      x = ∑ i, c i • x'' i ∧
      (∀ i, f (x'' i) ≠ ⊤) ∧
      z = ((∑ i, c i * (f (x'' i)).toReal : Real) : EReal) := by
  have hpos : ∃ i, 0 < c i := by
    by_contra h
    have hzero : ∀ i, c i = 0 := fun i =>
      le_antisymm (le_of_not_gt (not_exists.mp h i)) (hc i)
    exact hx_ne (by simpa [hzero] using hx)
  exact replace_zero_weight_points_of_cost_ne_top h_not_bot hc hpos hx hz hz_top

/-- For an extended-real function on ℝⁿ that avoids `⊥`, its convex hull at `x` is
the infimum of the extended-real costs of convex combinations of `n + 1` points with
barycenter `x`. Zero weights and function values of `⊤` are allowed. -/
theorem convexHullFunction_eq_sInf_convexCombination_add_one {n : Nat}
    {f : (Fin n → Real) → EReal} (h_not_bot : ∀ x, f x ≠ (⊥ : EReal)) :
    ∀ x : Fin n → Real,
      convexHullFunction f x =
        sInf { z : EReal |
          ∃ (x' : Fin (n + 1) → Fin n → Real) (w : Fin (n + 1) → Real),
            w ∈ standardSimplex ℝ (Fin (n + 1)) ∧
              x = (∑ i, w i • x' i) ∧
              z = ∑ i, ((w i : Real) : EReal) * f (x' i) } := by
  classical
  intro x
  let B0 : Set EReal :=
    { z : EReal |
      ∃ (m : Nat) (lam : Fin m → Real) (x' : Fin m → (Fin n → Real)),
        (∀ i, 0 ≤ lam i) ∧
        (Finset.univ.sum (fun i => lam i) = 1) ∧
        (Finset.univ.sum (fun i => lam i • x' i) = x) ∧
        z = Finset.univ.sum (fun i => ((lam i : Real) : EReal) * f (x' i)) }
  let B1 : Set EReal :=
    { z : EReal |
      ∃ m : Nat, m ≤ n + 1 ∧
        ∃ (x' : Fin m → Fin n → Real) (w : Fin m → Real),
          w ∈ standardSimplex ℝ (Fin m) ∧
            x = (∑ i, w i • x' i) ∧
            z = ∑ i, ((w i : Real) : EReal) * f (x' i) }
  let B2 : Set EReal :=
    { z : EReal |
      ∃ (x' : Fin (n + 1) → Fin n → Real) (w : Fin (n + 1) → Real),
        w ∈ standardSimplex ℝ (Fin (n + 1)) ∧
          x = (∑ i, w i • x' i) ∧
          z = ∑ i, ((w i : Real) : EReal) * f (x' i) }
  have hconv :
      convexHullFunction f x = sInf B0 := by
    simpa [B0] using
      (convexHullFunction_eq_sInf_convexCombination (g := f) h_not_bot x)
  have B1_to_B0 : ∀ {z}, z ∈ B1 → z ∈ B0 := by
    intro z hz
    rcases hz with ⟨m, _hm, x', w, hw, hxcomb, hz⟩
    rcases hw with ⟨hw_nonneg, hw_sum⟩
    refine ⟨m, w, x', hw_nonneg, ?_, ?_, ?_⟩
    · simpa using hw_sum
    · simpa using hxcomb.symm
    · simp [hz]
  have B0_to_B1_exists_le :
      ∀ {z}, z ∈ B0 → ∃ z1, z1 ∈ B1 ∧ z1 ≤ z := by
    intro z hz
    rcases hz with ⟨m, lam, x', h0, hsum1, hsumx, hz⟩
    have hw : lam ∈ standardSimplex ℝ (Fin m) := ⟨h0, by simpa using hsum1⟩
    have hxcomb : x = (∑ i, lam i • x' i) := by
      simpa using hsumx.symm
    by_cases hz_top : z = ⊤
    ·
      let x1 : Fin 1 → Fin n → Real := fun _ => x
      let w1 : Fin 1 → Real := fun _ => 1
      have hw1 : w1 ∈ standardSimplex ℝ (Fin 1) := by
        refine ⟨?_, ?_⟩
        · intro i
          simp [w1]
        · simp [w1]
      have hx1 : x = (∑ i, w1 i • x1 i) := by
        simp [x1, w1]
      have hm1 : (1 : Nat) ≤ n + 1 := by
        exact Nat.succ_le_succ (Nat.zero_le n)
      refine ⟨f x, ?_, ?_⟩
      · refine ⟨1, hm1, x1, w1, hw1, hx1, ?_⟩
        simp [x1, w1]
      · simp [hz_top]
    ·
      rcases
          toReal_objective_of_sum_ne_top_for_weights (h_not_bot := h_not_bot) (x := x)
            (x' := x') (w := lam) (z := z) hw hxcomb hz hz_top with
        ⟨x'', hx'', hnot_top, hz_coe⟩
      let a : Fin m → Real := fun i => (f (x'' i)).toReal
      rcases
          exists_shorter_convexCombination_obj_le (n := n) (k := m) (p := x'') (w := lam)
            (x := x) (a := a) hw hx'' with
        ⟨m', hm', e, w', hw', hx', hobj_le⟩
      let z1 : EReal := ∑ j, ((w' j : Real) : EReal) * f (x'' (e j))
      have hz1_mem : z1 ∈ B1 := by
        refine ⟨m', hm', (fun j => x'' (e j)), w', hw', ?_, rfl⟩
        simpa using hx'
      have hz1_coe :
          z1 = ((∑ j, w' j * a (e j) : Real) : EReal) := by
        have hsum' :
            ∑ j, ((w' j : Real) : EReal) * f (x'' (e j)) =
              ∑ j, ((w' j * a (e j) : Real) : EReal) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          have htop : f (x'' (e j)) ≠ ⊤ := hnot_top (e j)
          have hbot : f (x'' (e j)) ≠ ⊥ := h_not_bot (x'' (e j))
          have hcoe : (a (e j) : EReal) = f (x'' (e j)) := by
            simpa [a] using (EReal.coe_toReal htop hbot)
          calc
            ((w' j : Real) : EReal) * f (x'' (e j))
                = ((w' j : Real) : EReal) * (a (e j) : EReal) := by simp [hcoe]
            _ = ((w' j * a (e j) : Real) : EReal) := by simp [EReal.coe_mul]
        have hsum'' :
            ∑ j, ((w' j * a (e j) : Real) : EReal) =
              ((∑ j, w' j * a (e j) : Real) : EReal) := by
          exact (EReal.coe_finsetSum Finset.univ (fun j => w' j * a (e j))).symm
        calc
          z1 = ∑ j, ((w' j : Real) : EReal) * f (x'' (e j)) := rfl
          _ = ((∑ j, w' j * a (e j) : Real) : EReal) := by exact hsum'.trans hsum''
      have hz1_le : z1 ≤ z := by
        have hobj_le' :
            ((∑ j, w' j * a (e j) : Real) : EReal) ≤
              ((∑ i, lam i * a i : Real) : EReal) :=
          (EReal.coe_le_coe_iff).2 hobj_le
        simpa [a, hz1_coe, hz_coe] using hobj_le'
      exact ⟨z1, hz1_mem, hz1_le⟩
  have B2_to_B1 : ∀ {z}, z ∈ B2 → z ∈ B1 := by
    intro z hz
    rcases hz with ⟨x', w, hw, hxcomb, hz⟩
    refine ⟨n + 1, le_rfl, x', w, hw, hxcomb, hz⟩
  have B1_to_B2_exists_le :
      ∀ {z}, z ∈ B1 → ∃ z2, z2 ∈ B2 ∧ z2 ≤ z := by
    intro z hz
    rcases hz with ⟨m, hm, x', w, hw, hxcomb, hz⟩
    rcases
        pad_convexCombination_to_fin_add_one (f := f) (n := n) (m := m) hm (x' := x') (w := w) hw with
      ⟨x'', w'', hw'', hx'', hz''⟩
    have hxcomb' : x = (∑ i, w'' i • x'' i) := by
      calc
        x = (∑ i, w i • x' i) := hxcomb
        _ = (∑ i, w'' i • x'' i) := by symm; exact hx''
    refine ⟨z, ?_, le_rfl⟩
    refine ⟨x'', w'', hw'', hxcomb', ?_⟩
    calc
      z = ∑ i, ((w i : Real) : EReal) * f (x' i) := hz
      _ = ∑ i, ((w'' i : Real) : EReal) * f (x'' i) := by symm; exact hz''
  have hle01 : sInf B0 ≤ sInf B1 := by
    refine le_sInf ?_
    intro z hz
    exact sInf_le (B1_to_B0 hz)
  have hge01 : sInf B1 ≤ sInf B0 := by
    refine le_sInf ?_
    intro z hz
    rcases B0_to_B1_exists_le hz with ⟨z1, hz1, hz1le⟩
    exact le_trans (sInf_le hz1) hz1le
  have hEq01 : sInf B0 = sInf B1 := le_antisymm hle01 hge01
  have hle12 : sInf B1 ≤ sInf B2 := by
    refine le_sInf ?_
    intro z hz
    exact sInf_le (B2_to_B1 hz)
  have hge12 : sInf B2 ≤ sInf B1 := by
    refine le_sInf ?_
    intro z hz
    rcases B1_to_B2_exists_le hz with ⟨z2, hz2, hz2le⟩
    exact le_trans (sInf_le hz2) hz2le
  have hEq12 : sInf B1 = sInf B2 := le_antisymm hle12 hge12
  calc
    convexHullFunction f x = sInf B0 := hconv
    _ = sInf B1 := hEq01
    _ = sInf B2 := hEq12

/-- A positive right scalar multiple of the convex hull of a function avoiding `⊥`
is the infimum of costs of scaled convex combinations of `n + 1` points representing
the given vector. Zero weights and values of `⊤` are permitted. -/
lemma rightScalarMultiple_convexHull_eq_sInf_scaled
    {n : Nat} {f : (Fin n → Real) → EReal} (h_not_bot : ∀ x, f x ≠ (⊥ : EReal))
    {lam : Real} (hlam : 0 < lam) (x : Fin n → Real) :
    rightScalarMultiple (convexHullFunction f) lam x =
      sInf { z : EReal |
        ∃ (x' : Fin (n + 1) → Fin n → Real) (w : Fin (n + 1) → Real),
          w ∈ standardSimplex ℝ (Fin (n + 1)) ∧
            x = ∑ i, (lam * w i) • x' i ∧
            z = ∑ i, ((lam * w i : Real) : EReal) * f (x' i) } := by
  classical
  let B : Set EReal :=
    {z | ∃ (p : Fin (n + 1) → Fin n → ℝ) (w : Fin (n + 1) → ℝ),
      w ∈ standardSimplex ℝ (Fin (n + 1)) ∧
        lam⁻¹ • x = ∑ i, w i • p i ∧ z = ∑ i, (w i : EReal) * f (p i)}
  have hmap : (lam : EReal) * sInf B = sInf ((fun z : EReal => (lam : EReal) * z) '' B) := by
    rw [sInf_image]
    simpa only [EReal.mulPosOrderIso_apply] using
      (OrderIso.map_sInf (EReal.mulPosOrderIso lam hlam) B)
  have hcost (p : Fin (n + 1) → Fin n → ℝ) (w : Fin (n + 1) → ℝ) :
      (lam : EReal) * ∑ i, (w i : EReal) * f (p i) =
        ∑ i, ((lam * w i : ℝ) : EReal) * f (p i) := by
    rw [EReal.mul_finset_sum_of_nonneg_of_ne_top _ (EReal.coe_nonneg.mpr hlam.le)
      (EReal.coe_ne_top _)]
    simp only [EReal.coe_mul, mul_assoc]
  have hvector (p : Fin (n + 1) → Fin n → ℝ) (w : Fin (n + 1) → ℝ) :
      lam⁻¹ • x = ∑ i, w i • p i ↔ x = ∑ i, (lam * w i) • p i := by
    constructor
    · intro h
      simpa [Finset.smul_sum, smul_smul, hlam.ne'] using congrArg (fun y => lam • y) h
    · intro h
      simpa [Finset.smul_sum, smul_smul, ← mul_assoc, hlam.ne'] using
        congrArg (fun y => lam⁻¹ • y) h
  rw [rightScalarMultiple_pos (convexFunctionOn_convexHullFunction f) hlam x,
    convexHullFunction_eq_sInf_convexCombination_add_one h_not_bot (lam⁻¹ • x)]
  change (lam : EReal) * sInf B = _
  rw [hmap]
  apply congrArg sInf
  ext z
  constructor
  · rintro ⟨z₀, ⟨p, w, hw, hx, rfl⟩, rfl⟩
    exact ⟨p, w, hw, (hvector p w).mp hx, hcost p w⟩
  · rintro ⟨p, w, hw, hx, rfl⟩
    exact ⟨_, ⟨p, w, hw, (hvector p w).mpr hx, rfl⟩, hcost p w⟩

/-- For a function avoiding `⊥`, the infimum over positive right scalar multiples of
its convex hull equals the infimum over all positive scales and convex combinations of
`n + 1` points whose scaled barycenter is the given vector. -/
lemma sInf_pos_rightScalarMultiple_convexHull_eq_sInf_scaled
    {n : Nat} {f : (Fin n → Real) → EReal} (h_not_bot : ∀ x, f x ≠ (⊥ : EReal))
    (x : Fin n → Real) :
    sInf { z : EReal | ∃ lam : Real, 0 < lam ∧
      z = rightScalarMultiple (convexHullFunction f) lam x } =
      sInf { z : EReal |
        ∃ lam : Real, 0 < lam ∧
          ∃ (x' : Fin (n + 1) → Fin n → Real) (w : Fin (n + 1) → Real),
            w ∈ standardSimplex ℝ (Fin (n + 1)) ∧
              x = ∑ i, (lam * w i) • x' i ∧
              z = ∑ i, ((lam * w i : Real) : EReal) * f (x' i) } := by
  classical
  let g := convexHullFunction f
  let B : {lam : Real // 0 < lam} → Set EReal := fun lam =>
    { z : EReal |
      ∃ (x' : Fin (n + 1) → Fin n → Real) (w : Fin (n + 1) → Real),
        w ∈ standardSimplex ℝ (Fin (n + 1)) ∧
          x = ∑ i, (lam.1 * w i) • x' i ∧
          z = ∑ i, ((lam.1 * w i : Real) : EReal) * f (x' i) }
  have hset :
      { z : EReal |
        ∃ lam : Real, 0 < lam ∧ z = rightScalarMultiple g lam x } =
        Set.range (fun lam : {lam : Real // 0 < lam} =>
          rightScalarMultiple g lam.1 x) := by
    ext z
    constructor
    · rintro ⟨lam, hlam, rfl⟩
      exact ⟨⟨lam, hlam⟩, rfl⟩
    · rintro ⟨lam, rfl⟩
      exact ⟨lam.1, lam.2, rfl⟩
  have hB : ∀ lam : {lam : Real // 0 < lam}, rightScalarMultiple g lam.1 x = sInf (B lam) := by
    intro lam
    simpa [g, B] using
      (rightScalarMultiple_convexHull_eq_sInf_scaled
        (f := f) (h_not_bot := h_not_bot) (lam := lam.1) (hlam := lam.2) (x := x))
  have hS :
      sInf { z : EReal |
        ∃ lam : Real, 0 < lam ∧ z = rightScalarMultiple g lam x } =
          ⨅ lam : {lam : Real // 0 < lam}, sInf (B lam) := by
    calc
      sInf { z : EReal |
        ∃ lam : Real, 0 < lam ∧ z = rightScalarMultiple g lam x } =
          sInf (Set.range (fun lam : {lam : Real // 0 < lam} =>
            rightScalarMultiple g lam.1 x)) := by
              simp [hset]
      _ = ⨅ lam : {lam : Real // 0 < lam}, rightScalarMultiple g lam.1 x := by
            simpa using
              (sInf_range (f := fun lam : {lam : Real // 0 < lam} =>
                rightScalarMultiple g lam.1 x))
      _ = ⨅ lam : {lam : Real // 0 < lam}, sInf (B lam) := by
            refine iInf_congr ?_
            intro lam
            exact hB lam
  have hflat :
      (⨅ lam : {lam : Real // 0 < lam}, sInf (B lam)) =
        sInf {z : EReal | ∃ lam : {lam : Real // 0 < lam}, z ∈ B lam} := by
    calc
      _ = sInf (⋃ lam, B lam) := (sSup_iUnion (β := ERealᵒᵈ) B).symm
      _ = _ := congrArg sInf (Set.ext fun _ => Set.mem_iUnion)
  have hBset :
      {z : EReal | ∃ lam : {lam : Real // 0 < lam}, z ∈ B lam} =
        { z : EReal |
          ∃ lam : Real, 0 < lam ∧
            ∃ (x' : Fin (n + 1) → Fin n → Real) (w : Fin (n + 1) → Real),
              w ∈ standardSimplex ℝ (Fin (n + 1)) ∧
                x = ∑ i, (lam * w i) • x' i ∧
                z = ∑ i, ((lam * w i : Real) : EReal) * f (x' i) } := by
    ext z
    constructor
    · rintro ⟨lam, hz⟩
      rcases hz with ⟨x', w, hw, hxsum, hz⟩
      exact ⟨lam.1, lam.2, x', w, hw, hxsum, hz⟩
    · rintro ⟨lam, hlam, x', w, hw, hxsum, hz⟩
      exact ⟨⟨lam, hlam⟩, ⟨x', w, hw, hxsum, hz⟩⟩
  calc
    sInf { z : EReal |
        ∃ lam : Real, 0 < lam ∧ z = rightScalarMultiple g lam x } =
        ⨅ lam : {lam : Real // 0 < lam}, sInf (B lam) := hS
    _ = sInf {z : EReal | ∃ lam : {lam : Real // 0 < lam}, z ∈ B lam} := hflat
    _ = sInf { z : EReal |
        ∃ lam : Real, 0 < lam ∧
          ∃ (x' : Fin (n + 1) → Fin n → Real) (w : Fin (n + 1) → Real),
            w ∈ standardSimplex ℝ (Fin (n + 1)) ∧
              x = ∑ i, (lam * w i) • x' i ∧
              z = ∑ i, ((lam * w i : Real) : EReal) * f (x' i) } := by
        exact congrArg sInf hBset

/-- At a nonzero vector, the infimum of costs using positively scaled simplex weights
equals the infimum using arbitrary nonnegative weights on the same `n + 1` slots. -/
lemma sInf_scaledConvexCosts_eq_sInf_nonnegCosts
    {n : Nat} {f : (Fin n → Real) → EReal} {x : Fin n → Real} (hx : x ≠ 0) :
    sInf { z : EReal |
      ∃ lam : Real, 0 < lam ∧
        ∃ (x' : Fin (n + 1) → Fin n → Real) (w : Fin (n + 1) → Real),
          w ∈ standardSimplex ℝ (Fin (n + 1)) ∧
            x = ∑ i, (lam * w i) • x' i ∧
            z = ∑ i, ((lam * w i : Real) : EReal) * f (x' i) } =
      sInf { z : EReal |
        ∃ (x' : Fin (n + 1) → Fin n → Real) (c : Fin (n + 1) → Real),
          (∀ i, 0 ≤ c i) ∧
            x = ∑ i, c i • x' i ∧
            z = ∑ i, ((c i : Real) : EReal) * f (x' i) } := by
  classical
  let S1 : Set EReal :=
    { z : EReal |
      ∃ lam : Real, 0 < lam ∧
        ∃ (x' : Fin (n + 1) → Fin n → Real) (w : Fin (n + 1) → Real),
          w ∈ standardSimplex ℝ (Fin (n + 1)) ∧
            x = ∑ i, (lam * w i) • x' i ∧
            z = ∑ i, ((lam * w i : Real) : EReal) * f (x' i) }
  let S2 : Set EReal :=
    { z : EReal |
      ∃ (x' : Fin (n + 1) → Fin n → Real) (c : Fin (n + 1) → Real),
        (∀ i, 0 ≤ c i) ∧
          x = ∑ i, c i • x' i ∧
          z = ∑ i, ((c i : Real) : EReal) * f (x' i) }
  have hset : S1 = S2 := by
    ext z
    constructor
    · rintro ⟨lam, hlam, x', w, hw, hxsum, hz⟩
      let c : Fin (n + 1) → Real := fun i => lam * w i
      have hc : ∀ i, 0 ≤ c i := by
        intro i
        exact mul_nonneg (le_of_lt hlam) (hw.1 i)
      refine ⟨x', c, hc, ?_, ?_⟩
      · simpa [c] using hxsum
      · simpa [c] using hz
    · rintro ⟨x', c, hc, hxsum, hz⟩
      have hsum_pos : 0 < ∑ i, c i := by
        by_contra hpos
        have hle : ∑ i, c i ≤ 0 := le_of_not_gt hpos
        have hge : 0 ≤ ∑ i, c i := by
          refine Finset.sum_nonneg ?_
          intro i hi
          exact hc i
        have hsum0 : ∑ i, c i = 0 := le_antisymm hle hge
        have hzero : ∀ i, c i = 0 := by
          have hzero' :
              ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), c i = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg
              (s := (Finset.univ : Finset (Fin (n + 1))))
              (f := fun i => c i)
              (by intro i hi; exact hc i)).1 hsum0
          intro i
          exact hzero' i (by simp)
        have hx0 : x = 0 := by
          simpa [hzero] using hxsum
        exact (hx hx0).elim
      obtain ⟨lam, hlam, w, hw, hmul⟩ :=
        exists_pos_mul_stdSimplex_of_sum_pos c hc hsum_pos
      exact ⟨lam, hlam, x', w, hw, by simpa only [hmul] using hxsum,
        by simpa only [hmul] using hz⟩
  exact congrArg sInf hset

/-- Away from zero, the positively homogeneous convex function generated by the convex hull
of a bottom-free function on ℝⁿ is the infimum of the costs of its nonnegative linear
representations on `n + 1` slots. Zero coefficients allow shorter representations. -/
theorem posHomGen_convexHull_eq_sInf_nonnegCosts
    {n : Nat} {f : (Fin n → Real) → EReal} (h_not_bot : ∀ x, f x ≠ (⊥ : EReal)) :
    ∀ x : Fin n → Real,
      x ≠ 0 →
        positivelyHomogeneousConvexFunctionGenerated (convexHullFunction f) x =
          sInf { z : EReal |
            ∃ (x' : Fin (n + 1) → Fin n → Real) (c : Fin (n + 1) → Real),
              (∀ i, 0 ≤ c i) ∧
                (∑ i, c i • x' i = x) ∧
                z = ∑ i, ((c i : Real) : EReal) * f (x' i) } := by
  classical
  intro x hx
  by_cases hfinite : ∃ x0, f x0 ≠ (⊤ : EReal)
  ·
    have hpos :
        positivelyHomogeneousConvexFunctionGenerated (convexHullFunction f) x =
          sInf { z : EReal |
            ∃ lam : Real, 0 < lam ∧
              z = rightScalarMultiple (convexHullFunction f) lam x } :=
      posHomGen_convexHull_eq_sInf_pos_smul hfinite x hx
    have hstep1 :=
      ReasLib.Analysis.Convex.sInf_pos_rightScalarMultiple_convexHull_eq_sInf_scaled
        (f := f) (h_not_bot := h_not_bot) (x := x)
    have hstep2 :=
      ReasLib.Analysis.Convex.sInf_scaledConvexCosts_eq_sInf_nonnegCosts (f := f) (x := x) hx
    have hstep2' :
        sInf { z : EReal |
          ∃ lam : Real, 0 < lam ∧
            ∃ (x' : Fin (n + 1) → Fin n → Real) (w : Fin (n + 1) → Real),
              w ∈ standardSimplex ℝ (Fin (n + 1)) ∧
                x = ∑ i, (lam * w i) • x' i ∧
                z = ∑ i, ((lam * w i : Real) : EReal) * f (x' i) } =
          sInf { z : EReal |
            ∃ (x' : Fin (n + 1) → Fin n → Real) (c : Fin (n + 1) → Real),
              (∀ i, 0 ≤ c i) ∧
                (∑ i, c i • x' i = x) ∧
                z = ∑ i, ((c i : Real) : EReal) * f (x' i) } := by
      simpa [eq_comm] using hstep2
    exact hpos.trans (hstep1.trans hstep2')
  ·
    have htop : ∀ x, f x = (⊤ : EReal) := by
      intro x0
      by_contra hx0
      exact hfinite ⟨x0, hx0⟩
    have hconv_top :
        ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real)))
          (fun _ : Fin n → Real => (⊤ : EReal)) := by
      have hE :
          epigraph (Set.univ : Set (Fin n → Real))
              (fun _ : Fin n → Real => (⊤ : EReal)) =
            (∅ : Set ((Fin n → Real) × Real)) := by
        ext p
        constructor
        · intro hp
          rcases hp with ⟨-, hp⟩
          have htop' : (p.2 : EReal) = ⊤ := (top_le_iff).1 hp
          exact (EReal.coe_ne_top _ htop').elim
        · intro hp
          cases hp
      have hconv_empty :
          Convex ℝ (∅ : Set ((Fin n → Real) × Real)) := by
        simpa using (convex_empty : Convex ℝ (∅ : Set ((Fin n → Real) × Real)))
      simpa [ConvexFunctionOn, hE] using hconv_empty
    have hle_top : (fun _ : Fin n → Real => (⊤ : EReal)) ≤ f := by
      intro x0
      simp [htop x0]
    have hle_conv :
        (fun _ : Fin n → Real => (⊤ : EReal)) ≤ convexHullFunction f :=
      (convexHullFunction_greatest_convex_minorant (g := f)).2.2
        (fun _ => (⊤ : EReal)) hconv_top hle_top
    have hconvHull_top : ∀ y, convexHullFunction f y = (⊤ : EReal) := by
      intro y
      have htop_y : (⊤ : EReal) ≤ convexHullFunction f y := by
        simpa using hle_conv y
      exact (top_le_iff).1 htop_y
    have hepigraph_empty :
        epigraph (Set.univ : Set (Fin n → Real)) (convexHullFunction f) =
          (∅ : Set ((Fin n → Real) × Real)) := by
      ext p
      constructor
      · intro hp
        rcases hp with ⟨-, hp⟩
        have htop' : (p.2 : EReal) = ⊤ := by
          have hp' : (⊤ : EReal) ≤ p.2 := by
            convert hp using 1; simp [hconvHull_top p.1]
          exact (top_le_iff).1 hp'
        exact (EReal.coe_ne_top _ htop').elim
      · intro hp
        cases hp
    have hconv :
        ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) (convexHullFunction f) := by
      simpa using (convexHullFunction_greatest_convex_minorant (g := f)).1
    have hempty :
        { μ : ℝ | (x, μ) ∈ convexConeGeneratedEpigraph (convexHullFunction f) } = ∅ := by
      ext μ
      constructor
      · intro hmem
        have hmem' :=
          (mem_convexConeGeneratedEpigraph_iff (h := convexHullFunction f) hconv).1 hmem
        rcases hmem' with hzero | ⟨lam, hlam, hmem'⟩
        ·
          have hx0 : x = 0 := by
            simpa using congrArg Prod.fst hzero
          exact (hx hx0).elim
        ·
          have hmem'' : (x, μ) ∈ (∅ : Set ((Fin n → Real) × Real)) := by
            convert hmem' using 1; simp [hepigraph_empty]
          exact hmem''.elim
      · intro hmem
        cases hmem
    have hleft : positivelyHomogeneousConvexFunctionGenerated (convexHullFunction f) x = ⊤ := by
      simp [positivelyHomogeneousConvexFunctionGenerated, hempty]
    have hright :
        sInf { z : EReal |
          ∃ (x' : Fin (n + 1) → Fin n → Real) (c : Fin (n + 1) → Real),
            (∀ i, 0 ≤ c i) ∧
              (∑ i, c i • x' i = x) ∧
              z = ∑ i, ((c i : Real) : EReal) * f (x' i) } = ⊤ := by
      refine le_antisymm ?_ ?_
      · exact le_top
      ·
        refine le_sInf ?_
        intro z hz
        rcases hz with ⟨x', c, hc, hxsum, hz⟩
        have hpos : ∃ i, 0 < c i := by
          by_contra hpos
          have hzero : ∀ i, c i = 0 := by
            intro i
            have hle : c i ≤ 0 := le_of_not_gt ((not_exists.mp hpos) i)
            exact le_antisymm hle (hc i)
          have hx0 : x = 0 := by
            simpa [hzero] using hxsum.symm
          exact (hx hx0).elim
        rcases hpos with ⟨i0, hi0⟩
        have hterm_top :
            ((c i0 : Real) : EReal) * f (x' i0) = ⊤ := by
          have hposE : (0 : EReal) < (c i0 : EReal) := (EReal.coe_pos).2 hi0
          simpa [htop (x' i0)] using
            (EReal.mul_top_of_pos (x := (c i0 : EReal)) hposE)
        have hsum_top :
            (∑ i, ((c i : Real) : EReal) * f (x' i)) = ⊤ := by
          have hsum :=
            (Finset.add_sum_erase (s := Finset.univ)
              (f := fun i => ((c i : Real) : EReal) * f (x' i))
              (a := i0) (h := by simp))
          calc
            (∑ i, ((c i : Real) : EReal) * f (x' i)) =
                ((c i0 : Real) : EReal) * f (x' i0) +
                  (Finset.univ.erase i0).sum
                    (fun i => ((c i : Real) : EReal) * f (x' i)) := by
              simpa using hsum.symm
            _ = ⊤ := by
              have hsum_ne_bot :
                  (Finset.univ.erase i0).sum
                      (fun i => ((c i : Real) : EReal) * f (x' i)) ≠ ⊥ := by
                refine
                  EReal.finset_sum_ne_bot (Finset.univ.erase i0)
                    (fun i => ((c i : Real) : EReal) * f (x' i)) ?_
                intro i hi
                have hne_bot : f (x' i) ≠ ⊥ := h_not_bot (x' i)
                refine (EReal.mul_ne_bot ((c i : Real) : EReal) (f (x' i))).2 ?_
                refine ⟨?_, ?_, ?_, ?_⟩
                · left
                  exact EReal.coe_ne_bot _
                · right
                  exact hne_bot
                · left
                  exact EReal.coe_ne_top _
                · left
                  exact (EReal.coe_nonneg).2 (hc i)
              simpa [hterm_top] using (EReal.top_add_of_ne_bot hsum_ne_bot)
        have hz' : z = ⊤ := by
          simp [hz, hsum_top]
        simp [hz']
    simp [hleft, hright]

/-- A nonzero point of the effective domain of the positively
homogeneous hull of a convex-hull family admits a finite witness whose support points already
lie in the effective domains of the original family members. -/
theorem exists_domainWitness_of_mem_posHomHull
    {n : ℕ} {ι : Type*}
    (g : ι → (Fin n → ℝ) → EReal)
    (hgProper : ∀ i : ι, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (g i))
    {x : Fin n → ℝ}
    (hx_ne : x ≠ 0)
    (hxDom :
      x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ))
        (positivelyHomogeneousConvexFunctionGenerated (convexHullFunctionFamily g))) :
    ∃ m : ℕ, m ≤ n + 1 ∧
      ∃ idx : Fin m → ι, ∃ x' : Fin m → Fin n → ℝ, ∃ c : Fin m → ℝ,
        (∀ j : Fin m, 0 < c j) ∧
        x = ∑ j : Fin m, c j • x' j ∧
        AffineIndependent ℝ x' ∧
        ∀ j : Fin m, x' j ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) (g (idx j)) := by
  classical
  let k : (Fin n → ℝ) → EReal :=
    positivelyHomogeneousConvexFunctionGenerated (convexHullFunctionFamily g)
  let S : Set EReal :=
    { z : EReal |
      ∃ m : Nat, m ≤ n + 1 ∧
        ∃ (idx : Fin m → ι) (x' : Fin m → Fin n → ℝ) (c : Fin m → ℝ),
          (∀ j, 0 < c j) ∧
            x = ∑ j, c j • x' j ∧
            AffineIndependent ℝ x' ∧
            z = ∑ j, ((c j : ℝ) : EReal) * g (idx j) (x' j) }
  have hk_repr :
      k x = sInf S := by
    simpa [k, S] using
      ReasLib.Analysis.Convex.posHomGen_convexHullFamily_eq_sInf_affineIndependent
        (fᵢ := g) hgProper x hx_ne
  have hk_ne_top : k x ≠ (⊤ : EReal) := by
    have hxlt : k x < (⊤ : EReal) := by
      simpa [k, effectiveDomain_eq] using hxDom
    exact (lt_top_iff_ne_top).1 hxlt
  have hWitnessFinite :
      ∃ z ∈ S, z ≠ (⊤ : EReal) := by
    by_contra hNoFinite
    push Not at hNoFinite
    have hsInf_top : sInf S = (⊤ : EReal) := by
      apply le_antisymm le_top
      exact le_sInf (by
        intro z hz
        simp [hNoFinite z hz])
    exact hk_ne_top (hk_repr.trans hsInf_top)
  rcases hWitnessFinite with ⟨z, hzS, hz_ne_top⟩
  rcases hzS with ⟨m, hm, idx, x', c, hcpos, hxsum, hAffInd, hzEq⟩
  refine ⟨m, hm, idx, x', c, hcpos, hxsum, hAffInd, ?_⟩
  intro j
  have hfinite :=
    EReal.ne_top_of_pos_weighted_sum_ne_top Finset.univ c (fun i => g (idx i) (x' i))
      (fun i _ => hcpos i) (fun i _ => (hgProper (idx i)).2.2 _ (Set.mem_univ _))
      (hzEq ▸ hz_ne_top) j (Finset.mem_univ j)
  simpa [effectiveDomain_eq, lt_top_iff_ne_top] using hfinite

/-- If every member-domain point has zero pairing with `y`, then the
same holds for every nonzero point in the effective domain of the generated positively
homogeneous hull. -/
theorem dotProduct_eq_zero_of_mem_posHomHull
    {n : ℕ} {ι : Type*}
    (g : ι → (Fin n → ℝ) → EReal)
    (hgProper : ∀ i : ι, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (g i))
    (y : Fin n → ℝ)
    (hZero :
      ∀ i : ι, ∀ xStar ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) (g i),
        dotProduct xStar y = 0)
    {x : Fin n → ℝ}
    (hx_ne : x ≠ 0)
    (hxDom :
      x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ))
        (positivelyHomogeneousConvexFunctionGenerated (convexHullFunctionFamily g))) :
    dotProduct x y = 0 := by
  rcases ReasLib.Analysis.Convex.exists_domainWitness_of_mem_posHomHull
      g hgProper hx_ne hxDom with
    ⟨m, -, idx, x', c, -, hxsum, -, hxDom'⟩
  have hdot :
      dotProduct x y = ∑ j : Fin m, c j * dotProduct (x' j) y := by
    calc
      dotProduct x y = dotProduct (∑ j : Fin m, c j • x' j) y := by rw [hxsum]
      _ = ∑ j : Fin m, dotProduct (c j • x' j) y := by
            simpa using (sum_dotProduct (s := (Finset.univ : Finset (Fin m)))
              (u := fun j : Fin m => c j • x' j) (v := y))
      _ = ∑ j : Fin m, c j * dotProduct (x' j) y := by
            simp [smul_eq_mul]
  have hzeroTerms : ∀ j : Fin m, dotProduct (x' j) y = 0 := by
    intro j
    exact hZero (idx j) (x' j) (hxDom' j)
  rw [hdot]
  have : ∑ j : Fin m, c j * dotProduct (x' j) y = ∑ j : Fin m, 0 := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    simp [hzeroTerms j]
  simp [this]

end ReasLib.Analysis.Convex
