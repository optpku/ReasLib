/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Data.Finset.Piecewise
import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.MidpointZero
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Midpoint bisection of coordinate boxes

Bisecting one coordinate of a real box at its midpoint halves that side length and
preserves every other side length. If each block of `n` steps in dimension `n`
visits every coordinate, it visits each exactly once. The side-length vector
is therefore halved after each block.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 3.
-/

/-- A midpoint coordinate bisection step replaces one endpoint at coordinate `i` by the corresponding
coordinate of `midpoint ℝ a b` and leaves the other endpoint and coordinates unchanged. For
ordered endpoints this keeps one half of the `i`-th interval of the box `Set.Icc a b`. -/
@[expose] public def IsMidpointCoordinateBisectionStep
    {n : ℕ} (a b a' b' : Fin n → ℝ) (i : Fin n) : Prop :=
  let midpointBox := midpoint ℝ a b
  (a' = a ∧ b' = Function.update b i (midpointBox i)) ∨
    (a' = Function.update a i (midpointBox i) ∧ b' = b)

/-- In a midpoint coordinate bisection step, the signed endpoint difference at the bisected
coordinate is exactly halved. -/
-- Proof sketch: split into the two cases in `IsMidpointCoordinateBisectionStep`; in each case,
-- evaluate the updated endpoint at `i` and simplify the resulting difference.
public theorem IsMidpointCoordinateBisectionStep.coordinateLength_eq_half
    {n : ℕ} {a b a' b' : Fin n → ℝ} {i : Fin n}
    (h : IsMidpointCoordinateBisectionStep a b a' b' i) :
    b' i - a' i = (b i - a i) / 2 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [pi_midpoint_apply, midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul, div_eq_mul_inv,
      mul_add]
    ring_nf
  · simp [pi_midpoint_apply, midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul, div_eq_mul_inv,
      mul_add]
    ring_nf

/-- In a midpoint coordinate bisection step, the signed endpoint-difference vector is unchanged
away from the bisected coordinate, where the difference is halved. -/
public theorem midpointCoordinateBisectionStep_sideLengths_eq_update
    {n : ℕ} {a b a' b' : Fin n → ℝ} {i : Fin n}
    (h : IsMidpointCoordinateBisectionStep a b a' b' i) :
    b' - a' = Function.update (b - a) i ((b i - a i) / 2) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simpa [Function.update_self] using h.coordinateLength_eq_half
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hj]

/-- Every coordinate direction is selected at least once in each block of `n` consecutive
midpoint bisection steps. -/
@[expose] public def CoordinateBox.BisectionBlockCoversAllCoordinates
    (n : ℕ) (bisectedCoordinate : ℕ → Fin n) : Prop :=
  ∀ k (i : Fin n), ∃ t ∈ Finset.Icc k (k + n - 1), bisectedCoordinate t = i

/-- In any block of `n` consecutive midpoint bisection steps satisfying the block-coverage
hypothesis, the coordinate-selection map is a permutation of `Fin n`. -/
public theorem CoordinateBox.BisectionBlockCoversAllCoordinates.bijective
    {n : ℕ} (bisectedCoordinate : ℕ → Fin n)
    (hcover : CoordinateBox.BisectionBlockCoversAllCoordinates n bisectedCoordinate)
    (k : ℕ) :
    Function.Bijective (fun t : Fin n ↦ bisectedCoordinate (k + t)) := by
  cases n with
  | zero =>
      refine ⟨?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
  | succ n =>
      have hsurj :
          Function.Surjective (fun t : Fin (n + 1) ↦ bisectedCoordinate (k + t)) := by
        intro i
        rcases hcover k i with ⟨t, ht, hti⟩
        have htk : k ≤ t := (Finset.mem_Icc.mp ht).1
        have htn : t < k + (n + 1) := by
          have htn' : t ≤ k + (n + 1) - 1 := (Finset.mem_Icc.mp ht).2
          omega
        refine ⟨⟨t - k, by omega⟩, ?_⟩
        simpa [Nat.add_sub_of_le htk] using hti
      exact (Finite.surjective_iff_bijective).1 hsurj

/-- If every coordinate direction is bisected at least once in each block
of `n` consecutive steps, then after `n` steps every endpoint difference, and hence every side
length for ordered boxes, is halved. -/
-- Proof sketch: track the endpoint-difference vector `b k - a k`. Each step halves exactly the
-- coordinate indexed by `bisectedCoordinate k`. The block-covering hypothesis forces every
-- coordinate to be selected at least once in the next `n` steps, hence exactly once, so the whole
-- endpoint-difference vector is multiplied by `1 / 2`.
public theorem CoordinateBox.sideLengths_eq_half_after_bisection_block
    {n : ℕ} (a b : ℕ → Fin n → ℝ) (bisectedCoordinate : ℕ → Fin n)
    (hstep : ∀ k,
      IsMidpointCoordinateBisectionStep
        (a k) (b k) (a (k + 1)) (b (k + 1)) (bisectedCoordinate k))
    (hcover : CoordinateBox.BisectionBlockCoversAllCoordinates n bisectedCoordinate)
    (k : ℕ) :
    b (k + n) - a (k + n) = (1 / 2 : ℝ) • (b k - a k) := by
  classical
  cases n with
  | zero =>
      ext i
      exact Fin.elim0 i
  | succ n =>
      let side : ℕ → Fin (n + 1) → ℝ := fun m ↦ b m - a m
      let c : ℕ → Fin (n + 1) := fun t ↦ bisectedCoordinate (k + t)
      let updatedCoords : ℕ → Finset (Fin (n + 1)) := fun t ↦ (Finset.range t).image c
      let half : Fin (n + 1) → ℝ := fun j ↦ side k j / 2
      have hbij : Function.Bijective (fun t : Fin (n + 1) ↦ c t) := by
        simpa [c] using CoordinateBox.BisectionBlockCoversAllCoordinates.bijective bisectedCoordinate hcover k
      have hnotmem : ∀ {t : ℕ}, t < n + 1 → c t ∉ updatedCoords t := by
        intro t ht hmem
        rcases Finset.mem_image.mp hmem with ⟨u, hu, hcu⟩
        have hu' : u < n + 1 := lt_of_lt_of_le (Finset.mem_range.mp hu) (Nat.le_of_lt ht)
        have hEq : (⟨u, hu'⟩ : Fin (n + 1)) = ⟨t, ht⟩ := hbij.1 hcu
        have : u = t := by simpa using congrArg Fin.val hEq
        have hu_lt : u < t := Finset.mem_range.mp hu
        exact (Nat.ne_of_lt hu_lt) this
      have hupdated_succ :
          ∀ {t : ℕ}, t < n + 1 → updatedCoords (t + 1) = insert (c t) (updatedCoords t) := by
        intro t ht
        simp [updatedCoords, Finset.range_add_one]
      have hside_succ :
          ∀ m,
            side (m + 1) =
              Function.update (side m) (bisectedCoordinate m)
                ((side m (bisectedCoordinate m)) / 2) := by
        intro m
        simpa [side] using midpointCoordinateBisectionStep_sideLengths_eq_update (hstep m)
      have hprefix :
          ∀ t, t ≤ n + 1 →
            side (k + t) = (updatedCoords t).piecewise half (side k) := by
        intro t ht
        induction t with
        | zero =>
            funext j
            simp [updatedCoords, Finset.piecewise]
        | succ t ih =>
            have ht' : t < n + 1 := Nat.lt_of_succ_le ht
            have hstep_t :
                side (k + (t + 1)) =
                  Function.update (side (k + t)) (c t) ((side (k + t) (c t)) / 2) := by
              simpa [c, Nat.add_assoc] using hside_succ (k + t)
            calc
              side (k + (t + 1))
                  = Function.update (side (k + t)) (c t) ((side (k + t) (c t)) / 2) := hstep_t
              _ =
                  Function.update ((updatedCoords t).piecewise half (side k)) (c t)
                    (half (c t)) := by
                    rw [ih (Nat.le_of_lt ht')]
                    congr 1
                    rw [Finset.piecewise_eq_of_notMem _ _ _ (hnotmem ht')]
              _ = (insert (c t) (updatedCoords t)).piecewise half (side k) := by
                    symm
                    rw [Finset.piecewise_insert]
              _ = (updatedCoords (t + 1)).piecewise half (side k) := by
                    rw [hupdated_succ ht']
      have huniv : updatedCoords (n + 1) = Finset.univ := by
        ext j
        constructor
        · intro _
          simp
        · intro _
          rcases hbij.2 j with ⟨u, hu⟩
          exact Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr u.2, hu⟩
      calc
        b (k + (n + 1)) - a (k + (n + 1))
            = (updatedCoords (n + 1)).piecewise half (side k) := by
                simpa [side] using hprefix (n + 1) le_rfl
        _ = half := by
              rw [huniv]
              simp [half]
        _ = (1 / 2 : ℝ) • (b k - a k) := by
              ext j
              simp [half, side, Pi.smul_apply, div_eq_mul_inv, mul_comm]
