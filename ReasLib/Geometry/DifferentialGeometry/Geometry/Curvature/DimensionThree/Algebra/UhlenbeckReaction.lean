/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra.Components
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
open DifferentialGeometry.Geometry.Curvature (delta3)

namespace DifferentialGeometry.Dim3Reaction

open scoped BigOperators

noncomputable section

variable (R : Fin 3 → Fin 3 → ℝ)

def sc : ℝ := R 0 0 + R 1 1 + R 2 2

def rm (a b c d : Fin 3) : ℝ :=
  -R a c * delta3 b d + R b c * delta3 a d + R a d * delta3 b c - R b d * delta3 a c
    + (sc R / 2) * (delta3 a c * delta3 b d - delta3 b c * delta3 a d)

def Bt (a b c d : Fin 3) : ℝ := ∑ e, ∑ f, rm R a e b f * rm R c e d f

def Bsharp (a b c d : Fin 3) : ℝ :=
  Bt R a b c d - Bt R a b d c + Bt R a c b d - Bt R a d b c

def drift (a b c d : Fin 3) : ℝ :=
  ∑ p, (R a p * rm R p b c d + R b p * rm R a p c d
        + R c p * rm R a b p d + R d p * rm R a b c p)

def Cc (i j : Fin 3) : ℝ := ∑ k, ∑ l, rm R i k j l * R k l

def QRic (i j : Fin 3) : ℝ := -2 * Cc R i j - 2 * Rsq R i j

def QS : ℝ := 2 * normSq R

def KNQ (a b c d : Fin 3) : ℝ :=
  -QRic R a c * delta3 b d + QRic R b c * delta3 a d + QRic R a d * delta3 b c - QRic R b d * delta3 a c
    + (QS R / 2) * (delta3 a c * delta3 b d - delta3 b c * delta3 a d)

def Gg (a b c d : Fin 3) : ℝ :=
  4 * R a c * R b d - 4 * R a d * R b c
    + sc R * (-R a c * delta3 b d - delta3 a c * R b d + R b c * delta3 a d + delta3 b c * R a d)

def knC (a b c d : Fin 3) : ℝ :=
  -Cc R a c * delta3 b d + Cc R b c * delta3 a d + Cc R a d * delta3 b c - Cc R b d * delta3 a c
    + (-normSq R / 2) * (delta3 a c * delta3 b d - delta3 b c * delta3 a d)

def knRsq (a b c d : Fin 3) : ℝ :=
  -Rsq R a c * delta3 b d + Rsq R b c * delta3 a d + Rsq R a d * delta3 b c - Rsq R b d * delta3 a c

variable {R}

theorem driftG_eq_knRsq (hR : ∀ i j, R i j = R j i) (a b c d : Fin 3) :
    drift R a b c d + Gg R a b c d = 2 * knRsq R a b c d := by
  have hchain (i j : Fin 3) : (∑ x, R i x * R x j) = Rsq R i j := rfl
  have hdot (i j : Fin 3) : (∑ x, R i x * R j x) = Rsq R i j := by
    rw [Rsq]
    exact Finset.sum_congr rfl fun x _ => by rw [hR j x]
  have hsq (i j : Fin 3) : Rsq R i j = Rsq R j i := by
    unfold Rsq
    exact Finset.sum_congr rfl fun p _ => by
      rw [hR i p, hR p j, mul_comm]
  simp only [drift, rm, Gg, knRsq, sc, delta3, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [mul_ite, mul_one, mul_zero, mul_neg, Finset.sum_ite_irrel,
    Finset.sum_neg_distrib, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, reduceIte, Fin.isValue, Finset.sum_ite_eq, ite_mul,
    one_mul, zero_mul]
  simp_rw [hchain, hdot]
  rw [hsq c a, hsq d a, hsq d b, hsq c b]
  rw [hR c b, hR d a, hR d b, hR c a]
  split_ifs <;> ring

theorem rsq_comm (hR : ∀ i j, R i j = R j i) (i j : Fin 3) :
    Rsq R i j = Rsq R j i := by
  unfold Rsq
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hR i p, hR p j, mul_comm]

theorem cc_closed (hR : ∀ i j, R i j = R j i) (i j : Fin 3) :
    Cc R i j = 2 * Rsq R i j - 3 / 2 * sc R * R i j
      + (sc R ^ 2 / 2 - normSq R) * delta3 i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [Cc, Rsq, normSq, rm, sc, delta3, Fin.sum_univ_three, Fin.isValue,
      Fin.reduceFinMk, Fin.reduceEq, reduceIte] <;>
    (try simp only [hR 1 0, hR 2 0, hR 2 1]) <;> ring

private theorem minor_a0 (hR : ∀ i j, R i j = R j i) (b c d : Fin 3) :
    R 0 c * R b d - R 0 d * R b c =
      -(delta3 0 c * Rsq R b d + Rsq R 0 c * delta3 b d
          - delta3 0 d * Rsq R b c - Rsq R 0 d * delta3 b c)
        + sc R * (delta3 0 c * R b d + R 0 c * delta3 b d - delta3 0 d * R b c - R 0 d * delta3 b c)
        - ((sc R ^ 2 - normSq R) / 2) * (delta3 0 c * delta3 b d - delta3 0 d * delta3 b c) := by
  fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp only [Rsq, normSq, sc, delta3, Fin.sum_univ_three, Fin.isValue,
      Fin.reduceFinMk, Fin.reduceEq, reduceIte] <;>
    (try simp only [hR 1 0, hR 2 0, hR 2 1]) <;> ring

private theorem minor_a1 (hR : ∀ i j, R i j = R j i) (b c d : Fin 3) :
    R 1 c * R b d - R 1 d * R b c =
      -(delta3 1 c * Rsq R b d + Rsq R 1 c * delta3 b d
          - delta3 1 d * Rsq R b c - Rsq R 1 d * delta3 b c)
        + sc R * (delta3 1 c * R b d + R 1 c * delta3 b d - delta3 1 d * R b c - R 1 d * delta3 b c)
        - ((sc R ^ 2 - normSq R) / 2) * (delta3 1 c * delta3 b d - delta3 1 d * delta3 b c) := by
  fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp only [Rsq, normSq, sc, delta3, Fin.sum_univ_three, Fin.isValue,
      Fin.reduceFinMk, Fin.reduceEq, reduceIte] <;>
    (try simp only [hR 1 0, hR 2 0, hR 2 1]) <;> ring

private theorem minor_a2 (hR : ∀ i j, R i j = R j i) (b c d : Fin 3) :
    R 2 c * R b d - R 2 d * R b c =
      -(delta3 2 c * Rsq R b d + Rsq R 2 c * delta3 b d
          - delta3 2 d * Rsq R b c - Rsq R 2 d * delta3 b c)
        + sc R * (delta3 2 c * R b d + R 2 c * delta3 b d - delta3 2 d * R b c - R 2 d * delta3 b c)
        - ((sc R ^ 2 - normSq R) / 2) * (delta3 2 c * delta3 b d - delta3 2 d * delta3 b c) := by
  fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp only [Rsq, normSq, sc, delta3, Fin.sum_univ_three, Fin.isValue,
      Fin.reduceFinMk, Fin.reduceEq, reduceIte] <;>
    (try simp only [hR 1 0, hR 2 0, hR 2 1]) <;> ring

theorem minor_adj3 (hR : ∀ i j, R i j = R j i) (a b c d : Fin 3) :
    R a c * R b d - R a d * R b c =
      -(delta3 a c * Rsq R b d + Rsq R a c * delta3 b d
          - delta3 a d * Rsq R b c - Rsq R a d * delta3 b c)
        + sc R * (delta3 a c * R b d + R a c * delta3 b d - delta3 a d * R b c - R a d * delta3 b c)
        - ((sc R ^ 2 - normSq R) / 2) * (delta3 a c * delta3 b d - delta3 a d * delta3 b c) := by
  fin_cases a
  · exact minor_a0 hR b c d
  · exact minor_a1 hR b c d
  · exact minor_a2 hR b c d

private theorem bt_a0 (hR : ∀ i j, R i j = R j i) (b c d : Fin 3) :
    Bt R 0 b c d = -(R 0 b * R c d) + 2 * R 0 c * R b d
      + delta3 0 c * Rsq R b d + Rsq R 0 c * delta3 b d
      - 2 * delta3 0 b * Rsq R c d - 2 * Rsq R 0 b * delta3 c d
      + 3 / 2 * sc R * (R 0 b * delta3 c d + delta3 0 b * R c d)
      - sc R * (delta3 0 c * R b d + R 0 c * delta3 b d)
      + (normSq R - 3 / 4 * sc R ^ 2) * (delta3 0 b * delta3 c d)
      + sc R ^ 2 / 4 * (delta3 0 c * delta3 b d) := by
  fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp only [Bt, Rsq, normSq, rm, sc, delta3, Fin.sum_univ_three, Fin.isValue,
      Fin.reduceFinMk, Fin.reduceEq, reduceIte] <;>
    (try simp only [hR 1 0, hR 2 0, hR 2 1]) <;> ring

private theorem bt_a1 (hR : ∀ i j, R i j = R j i) (b c d : Fin 3) :
    Bt R 1 b c d = -(R 1 b * R c d) + 2 * R 1 c * R b d
      + delta3 1 c * Rsq R b d + Rsq R 1 c * delta3 b d
      - 2 * delta3 1 b * Rsq R c d - 2 * Rsq R 1 b * delta3 c d
      + 3 / 2 * sc R * (R 1 b * delta3 c d + delta3 1 b * R c d)
      - sc R * (delta3 1 c * R b d + R 1 c * delta3 b d)
      + (normSq R - 3 / 4 * sc R ^ 2) * (delta3 1 b * delta3 c d)
      + sc R ^ 2 / 4 * (delta3 1 c * delta3 b d) := by
  fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp only [Bt, Rsq, normSq, rm, sc, delta3, Fin.sum_univ_three, Fin.isValue,
      Fin.reduceFinMk, Fin.reduceEq, reduceIte] <;>
    (try simp only [hR 1 0, hR 2 0, hR 2 1]) <;> ring

private theorem bt_a2 (hR : ∀ i j, R i j = R j i) (b c d : Fin 3) :
    Bt R 2 b c d = -(R 2 b * R c d) + 2 * R 2 c * R b d
      + delta3 2 c * Rsq R b d + Rsq R 2 c * delta3 b d
      - 2 * delta3 2 b * Rsq R c d - 2 * Rsq R 2 b * delta3 c d
      + 3 / 2 * sc R * (R 2 b * delta3 c d + delta3 2 b * R c d)
      - sc R * (delta3 2 c * R b d + R 2 c * delta3 b d)
      + (normSq R - 3 / 4 * sc R ^ 2) * (delta3 2 b * delta3 c d)
      + sc R ^ 2 / 4 * (delta3 2 c * delta3 b d) := by
  fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp only [Bt, Rsq, normSq, rm, sc, delta3, Fin.sum_univ_three, Fin.isValue,
      Fin.reduceFinMk, Fin.reduceEq, reduceIte] <;>
    (try simp only [hR 1 0, hR 2 0, hR 2 1]) <;> ring

theorem bt_closed (hR : ∀ i j, R i j = R j i) (a b c d : Fin 3) :
    Bt R a b c d = -(R a b * R c d) + 2 * R a c * R b d
      + delta3 a c * Rsq R b d + Rsq R a c * delta3 b d
      - 2 * delta3 a b * Rsq R c d - 2 * Rsq R a b * delta3 c d
      + 3 / 2 * sc R * (R a b * delta3 c d + delta3 a b * R c d)
      - sc R * (delta3 a c * R b d + R a c * delta3 b d)
      + (normSq R - 3 / 4 * sc R ^ 2) * (delta3 a b * delta3 c d)
      + sc R ^ 2 / 4 * (delta3 a c * delta3 b d) := by
  fin_cases a
  · exact bt_a0 hR b c d
  · exact bt_a1 hR b c d
  · exact bt_a2 hR b c d

theorem bsharp_eq_knC (hR : ∀ i j, R i j = R j i) (a b c d : Fin 3) :
    Bsharp R a b c d = knC R a b c d := by
  have h1 := bt_closed hR a b c d
  have h2 := bt_closed hR a b d c
  have h3 := bt_closed hR a c b d
  have h4 := bt_closed hR a d b c
  have hc1 := cc_closed hR a c
  have hc2 := cc_closed hR b c
  have hc3 := cc_closed hR a d
  have hc4 := cc_closed hR b d
  have hm := minor_adj3 hR a b c d
  simp only [Bsharp, knC]
  simp only [hR d c, rsq_comm hR d c, DifferentialGeometry.Geometry.Curvature.delta3_symm d c]
    at h1 h2 h3 h4 hc1 hc2 hc3 hc4 hm ⊢
  linear_combination h1 - h2 + h3 - h4 + delta3 b d * hc1 - delta3 a d * hc2
    - delta3 b c * hc3 + delta3 a c * hc4 + hm

theorem reaction_match (hR : ∀ i j, R i j = R j i) (a b c d : Fin 3) :
    KNQ R a b c d + Gg R a b c d = -2 * Bsharp R a b c d - drift R a b c d := by
  have hd1 := bsharp_eq_knC hR a b c d
  have hd2 := driftG_eq_knRsq hR a b c d
  simp only [KNQ, QRic, QS, knC, knRsq] at hd1 hd2 ⊢
  linear_combination 2 * hd1 + hd2

end

end DifferentialGeometry.Dim3Reaction
