/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MixedHull
import Mathlib.Tactic

/-!
# Coefficients for finite mixed convex hulls

A point lies in the mixed convex hull of two fixed finite families exactly
when it is the sum of a convex combination of the point family and a
nonnegative linear combination of the direction family. The coefficients
are indexed by the original families, with only the point coefficients
required to sum to one.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 19.
-/

@[expose] public section

open scoped BigOperators Pointwise
open Topology

/-- A point belongs to the mixed hull of fixed finite families exactly when it admits nonnegative coefficients on those same families. -/
lemma mem_mixedConvexHull_range_iff_exists_coeffs
    {n k m : ℕ} (p : Fin k → Fin n → ℝ) (d : Fin m → Fin n → ℝ) {y : Fin n → ℝ}
    : y ∈ mixedConvexHull (n := n) (Set.range p) (Set.range d) ↔
    ∃ a : Fin k → ℝ, ∃ b : Fin m → ℝ,
      (∀ i, 0 ≤ a i) ∧
      (∀ j, 0 ≤ b j) ∧
      (∑ i, a i) = 1 ∧
      y = (∑ i, a i • p i) + (∑ j, b j • d j) := by
  constructor
  · intro hy
    classical
    rcases
        exists_strict_mixedConvexCombination_of_mem_mixedConvexHull
          (n := n) (S₀ := Set.range p) (S₁ := Set.range d) (x := y) hy with
      ⟨k', m', p', d', a', b', hp', hd', ha', hb', hsum', hy'⟩
    choose ip hip using hp'
    choose id hid using hd'
    let a : Fin k → ℝ :=
      fun i =>
        Finset.sum (Finset.univ.filter (fun u : Fin k' => ip u = i)) (fun t => a' t)
    let b : Fin m → ℝ :=
      fun j =>
        Finset.sum (Finset.univ.filter (fun u : Fin m' => id u = j)) (fun t => b' t)
    have ha_nonneg : ∀ i, 0 ≤ a i := by
      intro i
      unfold a
      refine Finset.sum_nonneg ?_
      intro t ht
      exact le_of_lt (ha' t)
    have hb_nonneg : ∀ j, 0 ≤ b j := by
      intro j
      unfold b
      refine Finset.sum_nonneg ?_
      intro t ht
      exact le_of_lt (hb' t)
    have hsum_a : (∑ i, a i) = 1 := by
      unfold a
      calc
        (∑ i, Finset.sum (Finset.univ.filter (fun u : Fin k' => ip u = i)) (fun t => a' t))
            = ∑ i, ∑ t, (if ip t = i then a' t else 0) := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                simpa using
                  (Finset.sum_filter (s := (Finset.univ : Finset (Fin k')))
                    (p := fun u : Fin k' => ip u = i) (f := fun t : Fin k' => a' t))
        _ = ∑ t, ∑ i, (if ip t = i then a' t else 0) := by
              simpa [Finset.sum_comm]
        _ = ∑ t, a' t := by
              refine Finset.sum_congr rfl ?_
              intro t ht
              simp
        _ = 1 := hsum'
    have hsum_points :
        (∑ i, a i • p i) = ∑ t, a' t • p (ip t) := by
      unfold a
      calc
        (∑ i,
          (Finset.sum (Finset.univ.filter (fun u : Fin k' => ip u = i)) (fun t => a' t)) • p i)
            = ∑ i, Finset.sum (Finset.univ.filter (fun u : Fin k' => ip u = i))
                (fun t => a' t • p i) := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                simpa using
                  (Finset.sum_smul
                    (s := Finset.univ.filter (fun u : Fin k' => ip u = i))
                    (f := fun t : Fin k' => a' t) (x := p i))
        _ = ∑ i, ∑ t, (if ip t = i then a' t • p i else 0) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              simpa using
                (Finset.sum_filter (s := (Finset.univ : Finset (Fin k')))
                  (p := fun u : Fin k' => ip u = i)
                  (f := fun t : Fin k' => a' t • p i))
        _ = ∑ t, ∑ i, (if ip t = i then a' t • p i else 0) := by
              simpa [Finset.sum_comm]
        _ = ∑ t, a' t • p (ip t) := by
              refine Finset.sum_congr rfl ?_
              intro t ht
              simp
    have hsum_dirs :
        (∑ j, b j • d j) = ∑ t, b' t • d (id t) := by
      unfold b
      calc
        (∑ j,
          (Finset.sum (Finset.univ.filter (fun u : Fin m' => id u = j)) (fun t => b' t)) • d j)
            = ∑ j, Finset.sum (Finset.univ.filter (fun u : Fin m' => id u = j))
                (fun t => b' t • d j) := by
                refine Finset.sum_congr rfl ?_
                intro j hj
                simpa using
                  (Finset.sum_smul
                    (s := Finset.univ.filter (fun u : Fin m' => id u = j))
                    (f := fun t : Fin m' => b' t) (x := d j))
        _ = ∑ j, ∑ t, (if id t = j then b' t • d j else 0) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              simpa using
                (Finset.sum_filter (s := (Finset.univ : Finset (Fin m')))
                  (p := fun u : Fin m' => id u = j)
                  (f := fun t : Fin m' => b' t • d j))
        _ = ∑ t, ∑ j, (if id t = j then b' t • d j else 0) := by
              simpa [Finset.sum_comm]
        _ = ∑ t, b' t • d (id t) := by
              refine Finset.sum_congr rfl ?_
              intro t ht
              simp
    have hsum_points' :
        (∑ t, a' t • p (ip t)) = (∑ t, a' t • p' t) := by
      refine Finset.sum_congr rfl ?_
      intro t ht
      simpa [hip t]
    have hsum_dirs' :
        (∑ t, b' t • d (id t)) = (∑ t, b' t • d' t) := by
      refine Finset.sum_congr rfl ?_
      intro t ht
      simpa [hid t]
    refine ⟨a, b, ha_nonneg, hb_nonneg, hsum_a, ?_⟩
    calc
      y = (∑ t, a' t • p' t) + (∑ t, b' t • d' t) := hy'
      _ = (∑ t, a' t • p (ip t)) + (∑ t, b' t • d (id t)) := by
            simp [hsum_points', hsum_dirs']
      _ = (∑ i, a i • p i) + (∑ j, b j • d j) := by
            simp [hsum_points, hsum_dirs]
  · rintro ⟨a, b, ha, hb, hsum, hrepr⟩
    exact mem_mixedConvexHull_range_of_exists_coeffs p d a b ha hb hsum hrepr
