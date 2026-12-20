/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Min Cui, Qiming Dai, Shu Miao, Wanli Ma, Yi Yuan, Zichen Wang, Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.UniformSpace.Pi
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Uniform continuity in the Euclidean plane

Euclidean distance in the real plane is bounded by the sum of the two
coordinate distances. Pairing uniformly continuous real-valued functions
gives a uniformly continuous map into the plane. Coordinate addition and
subtraction are uniformly continuous on the whole plane. The product map
fails uniform continuity, as `(t, 0)` and `(t, 1 / t)` become arbitrarily
close while their products differ by one.

## References

* Terence Tao, *Analysis II*, Section 2.3.
-/

namespace EuclideanSpace

/-- The Euclidean distance between two points in the real plane is at most
the sum of their coordinate distances. -/
public lemma dist_fin_two_le_add (a b c d : ℝ) :
    dist (!₂[a,b] : EuclideanSpace ℝ (Fin 2)) !₂[c,d] ≤ dist a c + dist b d := by
  have hdist :
      dist (!₂[a,b] : EuclideanSpace ℝ (Fin 2)) !₂[c,d]
        = Real.sqrt (dist a c ^ 2 + dist b d ^ 2) := by
    simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, pow_two]
  calc
    dist (!₂[a,b] : EuclideanSpace ℝ (Fin 2)) !₂[c,d]
        = Real.sqrt (dist a c ^ 2 + dist b d ^ 2) := hdist
    _ ≤ dist a c + dist b d := by
        have hnonneg1 : 0 ≤ dist a c := dist_nonneg
        have hnonneg2 : 0 ≤ dist b d := dist_nonneg
        have hsum_nonneg : 0 ≤ dist a c + dist b d := add_nonneg hnonneg1 hnonneg2
        have hsq : dist a c ^ 2 + dist b d ^ 2 ≤ (dist a c + dist b d) ^ 2 := by
          nlinarith [hnonneg1, hnonneg2]
        exact (Real.sqrt_le_iff).2 ⟨hsum_nonneg, hsq⟩

/-- Addition of the two coordinates of a point in the real Euclidean plane. -/
@[expose] public def coordAdd : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => p 0 + p 1

/-- Subtraction of the second coordinate from the first in the real Euclidean plane. -/
@[expose] public def coordSub : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => p 0 - p 1

/-- Multiplication of the two coordinates of a point in the real Euclidean plane. -/
@[expose] public def coordMul : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => p 0 * p 1

/-- Coordinate addition evaluates to the sum of the two coordinates. -/
@[simp] public theorem coordAdd_apply (p : EuclideanSpace ℝ (Fin 2)) :
    coordAdd p = p 0 + p 1 := rfl

/-- Coordinate subtraction evaluates to the difference of the two coordinates. -/
@[simp] public theorem coordSub_apply (p : EuclideanSpace ℝ (Fin 2)) :
    coordSub p = p 0 - p 1 := rfl

/-- Coordinate multiplication evaluates to the product of the two coordinates. -/
@[simp] public theorem coordMul_apply (p : EuclideanSpace ℝ (Fin 2)) :
    coordMul p = p 0 * p 1 := rfl

/-- Addition of coordinates is uniformly continuous on the real Euclidean plane. -/
public theorem uniformContinuous_coordAdd : UniformContinuous coordAdd := by
  have hcoord (i : Fin 2) :
      UniformContinuous (fun p : EuclideanSpace ℝ (Fin 2) => p i) := by
    have h : LipschitzWith 1 (fun p : EuclideanSpace ℝ (Fin 2) => p i) :=
      LipschitzWith.of_dist_le_mul fun p q => by
        simpa using PiLp.dist_apply_le p q i
    exact h.uniformContinuous
  exact (hcoord 0).add (hcoord 1)

/-- Subtraction of coordinates is uniformly continuous on the real Euclidean plane. -/
public theorem uniformContinuous_coordSub : UniformContinuous coordSub := by
  have hcoord (i : Fin 2) :
      UniformContinuous (fun p : EuclideanSpace ℝ (Fin 2) => p i) := by
    have h : LipschitzWith 1 (fun p : EuclideanSpace ℝ (Fin 2) => p i) :=
      LipschitzWith.of_dist_le_mul fun p q => by
        simpa using PiLp.dist_apply_le p q i
    exact h.uniformContinuous
  exact (hcoord 0).sub (hcoord 1)

/-- Multiplication of coordinates is not uniformly continuous on the real Euclidean plane. -/
public lemma not_uniformContinuous_coordMul :
    ¬ UniformContinuous coordMul := by
  intro huc
  have huc' := (Metric.uniformContinuous_iff).1 huc
  have hε : 0 < (1 / 2 : ℝ) := by
    norm_num
  rcases huc' (1 / 2 : ℝ) hε with ⟨δ, hδpos, hδ⟩
  rcases exists_nat_one_div_lt hδpos with ⟨n, hn⟩
  let t : ℝ := (n : ℝ) + 1
  have htpos : 0 < t := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by
      nlinarith
    simpa [t] using hpos
  have ht_ne : t ≠ 0 := ne_of_gt htpos
  let p : EuclideanSpace ℝ (Fin 2) := !₂[t, 0]
  let q : EuclideanSpace ℝ (Fin 2) := !₂[t, 1 / t]
  have hdist_pq : dist p q < δ := by
    have hdist_eq : dist p q = |t|⁻¹ := by
      simp [p, q, EuclideanSpace.dist_eq, Fin.sum_univ_two, pow_two]
    have hdist_eq' : dist p q = t⁻¹ := by
      simpa [abs_of_pos htpos] using hdist_eq
    have hlt : t⁻¹ < δ := by
      simpa [t] using hn
    simpa [hdist_eq'] using hlt
  have hdist_mul_lt : dist (coordMul p) (coordMul q) < (1 / 2 : ℝ) := hδ hdist_pq
  have hdist_mul_eq : dist (coordMul p) (coordMul q) = (1 : ℝ) := by
    simp [coordMul, p, q, ht_ne]
  have hlt : (1 : ℝ) < (1 / 2 : ℝ) := by
    rw [hdist_mul_eq] at hdist_mul_lt
    exact hdist_mul_lt
  linarith

end EuclideanSpace

namespace UniformContinuous

/-- Pairing two uniformly continuous real-valued functions gives a uniformly
continuous map to the real Euclidean plane. -/
public theorem euclidean_pair {X : Type*} [MetricSpace X] {f g : X → ℝ}
    (hf : UniformContinuous f) (hg : UniformContinuous g) :
    UniformContinuous
      (fun x : X => !₂[f x, g x] : X → EuclideanSpace ℝ (Fin 2)) := by
  apply (PiLp.uniformContinuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply uniformContinuous_pi.2
  intro i
  fin_cases i
  · exact hf
  · exact hg

end UniformContinuous
