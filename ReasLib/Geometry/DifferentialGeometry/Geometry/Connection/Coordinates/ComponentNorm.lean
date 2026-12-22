/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Tensor.RSTensor.Coordinates.Norm
import ReasLib.Algebra.BigOperators.Tuple
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.Coordinates.CovariantDerivativeContraction

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open scoped BigOperators

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

omit [DecidableEq Idx] in
theorem compL2Sq_contrTail_le {p q : ℕ}
    (A : (Fin (p + 1) → Idx) → Real) (B : (Fin (q + 1) → Idx) → Real) :
    DifferentialGeometry.Tensor0SBundle.compNormSqMulti (contrTail A B) ≤ DifferentialGeometry.Tensor0SBundle.compNormSqMulti A * DifferentialGeometry.Tensor0SBundle.compNormSqMulti B := by
  classical
  have hcs : ∀ idx : Fin (p + q) → Idx,
      (contrTail A B idx) ^ 2 ≤
        (∑ c : Idx, A (Fin.snoc (fun i : Fin p => idx (Fin.castAdd q i)) c) ^ 2) *
          (∑ c : Idx, B (Fin.snoc (fun j : Fin q => idx (Fin.natAdd p j)) c) ^ 2) := by
    intro idx
    rw [contrTail_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  calc
    DifferentialGeometry.Tensor0SBundle.compNormSqMulti (contrTail A B)
        = ∑ idx : Fin (p + q) → Idx, (contrTail A B idx) ^ 2 := rfl
    _ ≤ ∑ idx : Fin (p + q) → Idx,
          (∑ c : Idx, A (Fin.snoc (fun i : Fin p => idx (Fin.castAdd q i)) c) ^ 2) *
            (∑ c : Idx, B (Fin.snoc (fun j : Fin q => idx (Fin.natAdd p j)) c) ^ 2) :=
          Finset.sum_le_sum fun idx _ => hcs idx
    _ = (∑ a : Fin p → Idx, ∑ c : Idx, A (Fin.snoc a c) ^ 2) *
          (∑ b : Fin q → Idx, ∑ c : Idx, B (Fin.snoc b c) ^ 2) := by
          rw [Fintype.sum_fin_append]
          simp only [Fin.append_left, Fin.append_right]
          rw [← Finset.sum_mul_sum]
    _ = DifferentialGeometry.Tensor0SBundle.compNormSqMulti A * DifferentialGeometry.Tensor0SBundle.compNormSqMulti B := by
          rw [DifferentialGeometry.Tensor0SBundle.compNormSqMulti, DifferentialGeometry.Tensor0SBundle.compNormSqMulti, Fintype.sum_fin_snoc, Fintype.sum_fin_snoc]

def compL2 {r : ℕ} (T : (Fin r → Idx) → Real) : Real := Real.sqrt (DifferentialGeometry.Tensor0SBundle.compNormSqMulti T)

omit [DecidableEq Idx] in
theorem compL2_nonneg {r : ℕ} (T : (Fin r → Idx) → Real) : 0 ≤ compL2 T :=
  Real.sqrt_nonneg _

omit [DecidableEq Idx] in
theorem compL2_sq {r : ℕ} (T : (Fin r → Idx) → Real) : compL2 T ^ 2 = DifferentialGeometry.Tensor0SBundle.compNormSqMulti T := by
  rw [compL2, Real.sq_sqrt (DifferentialGeometry.Tensor0SBundle.compNormSqMulti_nonneg T)]

omit [DecidableEq Idx] in
theorem compL2Sq_comp_equiv {r r' : ℕ} (T : (Fin r → Idx) → Real) (e : Fin r ≃ Fin r') :
    DifferentialGeometry.Tensor0SBundle.compNormSqMulti (fun idx : Fin r' → Idx => T (fun i => idx (e i))) = DifferentialGeometry.Tensor0SBundle.compNormSqMulti T := by
  classical
  simp only [DifferentialGeometry.Tensor0SBundle.compNormSqMulti]
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Idx))
    (fun idx : Fin r' → Idx => T (fun i => idx (e i)) ^ 2)
    (fun g : Fin r → Idx => T g ^ 2) ?_
  intro idx
  have hfun : (e.symm.arrowCongr (Equiv.refl Idx)) idx = fun i => idx (e i) := by
    funext i
    simp [Equiv.arrowCongr_apply, Equiv.symm_symm]
  rw [hfun]

omit [DecidableEq Idx] in
theorem compL2_comp_equiv {r r' : ℕ} (T : (Fin r → Idx) → Real) (e : Fin r ≃ Fin r') :
    compL2 (fun idx : Fin r' → Idx => T (fun i => idx (e i))) = compL2 T := by
  rw [compL2, compL2, compL2Sq_comp_equiv]

omit [DecidableEq Idx] in
theorem compL2_contrTail_le {p q : ℕ}
    (A : (Fin (p + 1) → Idx) → Real) (B : (Fin (q + 1) → Idx) → Real) :
    compL2 (contrTail A B) ≤ compL2 A * compL2 B := by
  rw [compL2, compL2, compL2, ← Real.sqrt_mul (DifferentialGeometry.Tensor0SBundle.compNormSqMulti_nonneg A)]
  exact Real.sqrt_le_sqrt (compL2Sq_contrTail_le A B)

omit [DecidableEq Idx] in
theorem compL2_add_le {r : ℕ} (T U : (Fin r → Idx) → Real) :
    compL2 (fun idx => T idx + U idx) ≤ compL2 T + compL2 U := by
  have hCS : (∑ idx : Fin r → Idx, T idx * U idx) ≤ compL2 T * compL2 U := by
    have hle : (∑ idx : Fin r → Idx, T idx * U idx)
        ≤ Real.sqrt ((∑ idx : Fin r → Idx, T idx * U idx) ^ 2) := by
      rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
    calc ∑ idx : Fin r → Idx, T idx * U idx
        ≤ Real.sqrt ((∑ idx : Fin r → Idx, T idx * U idx) ^ 2) := hle
      _ ≤ Real.sqrt (DifferentialGeometry.Tensor0SBundle.compNormSqMulti T * DifferentialGeometry.Tensor0SBundle.compNormSqMulti U) :=
            Real.sqrt_le_sqrt
              (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun idx => T idx) (fun idx => U idx))
      _ = compL2 T * compL2 U := by rw [compL2, compL2, Real.sqrt_mul (DifferentialGeometry.Tensor0SBundle.compNormSqMulti_nonneg T)]
  have hsq : DifferentialGeometry.Tensor0SBundle.compNormSqMulti (fun idx => T idx + U idx) ≤ (compL2 T + compL2 U) ^ 2 := by
    have hexp : DifferentialGeometry.Tensor0SBundle.compNormSqMulti (fun idx => T idx + U idx)
        = DifferentialGeometry.Tensor0SBundle.compNormSqMulti T + 2 * (∑ idx : Fin r → Idx, T idx * U idx) + DifferentialGeometry.Tensor0SBundle.compNormSqMulti U := by
      simp only [DifferentialGeometry.Tensor0SBundle.compNormSqMulti]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ => by ring
    rw [hexp]
    have h1 := compL2_sq T
    have h2 := compL2_sq U
    nlinarith [hCS, compL2_nonneg T, compL2_nonneg U]
  rw [compL2]
  calc Real.sqrt (DifferentialGeometry.Tensor0SBundle.compNormSqMulti (fun idx => T idx + U idx))
      ≤ Real.sqrt ((compL2 T + compL2 U) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = compL2 T + compL2 U :=
          Real.sqrt_sq (add_nonneg (compL2_nonneg T) (compL2_nonneg U))

omit [DecidableEq Idx] in
theorem compL2_neg {r : ℕ} (T : (Fin r → Idx) → Real) :
    compL2 (fun idx => -T idx) = compL2 T := by
  simp only [compL2, DifferentialGeometry.Tensor0SBundle.compNormSqMulti]
  congr 1
  exact Finset.sum_congr rfl fun idx _ => by ring

omit [DecidableEq Idx] in
theorem compL2_sub_le {r : ℕ} (T U : (Fin r → Idx) → Real) :
    compL2 (fun idx => T idx - U idx) ≤ compL2 T + compL2 U := by
  have h := compL2_add_le T (fun idx => -U idx)
  rw [compL2_neg] at h
  simpa only [sub_eq_add_neg] using h

omit [DecidableEq Idx] in
theorem compL2_smul {r : ℕ} (c : Real) (T : (Fin r → Idx) → Real) :
    compL2 (fun idx => c * T idx) = |c| * compL2 T := by
  rw [compL2, compL2,
    show DifferentialGeometry.Tensor0SBundle.compNormSqMulti (fun idx => c * T idx) = c ^ 2 * DifferentialGeometry.Tensor0SBundle.compNormSqMulti T from by
      simp only [DifferentialGeometry.Tensor0SBundle.compNormSqMulti, Finset.mul_sum]
      exact Finset.sum_congr rfl fun idx _ => by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

end DifferentialGeometry.PDE.RicciFlow

namespace DifferentialGeometry.CheegerGromovCompactness

open scoped BigOperators

theorem pascal_sum (m : ℕ) (g : ℕ → ℝ) :
    (∑ c ∈ Finset.range (m + 1), (m.choose c : ℝ) * g (c + 1)) +
        (∑ c ∈ Finset.range (m + 1), (m.choose c : ℝ) * g c)
      = ∑ c ∈ Finset.range (m + 2), ((m + 1).choose c : ℝ) * g c := by
  rw [Finset.sum_range_succ' (fun c => ((m + 1).choose c : ℝ) * g c) (m + 1),
    Finset.sum_range_succ' (fun c => (m.choose c : ℝ) * g c) m]
  simp only [Nat.choose_succ_succ, Nat.cast_add, Nat.choose_zero_right, Nat.cast_one,
    add_mul, one_mul, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ (fun c => (m.choose (c + 1) : ℝ) * g (c + 1)) m,
    Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  ring

theorem pascal_sum_notop (m : ℕ) (g : ℕ → ℝ) :
    (∑ c ∈ Finset.range m, (m.choose c : ℝ) * g (c + 1)) +
        (∑ c ∈ Finset.range (m + 1), (m.choose c : ℝ) * g c)
      = ∑ c ∈ Finset.range (m + 1), ((m + 1).choose c : ℝ) * g c := by
  have h := pascal_sum m g
  rw [Finset.sum_range_succ (fun c => (m.choose c : ℝ) * g (c + 1)) m,
    show m + 2 = m + 1 + 1 from rfl,
    Finset.sum_range_succ (fun c => ((m + 1).choose c : ℝ) * g c) (m + 1),
    Nat.choose_self, Nat.choose_self] at h
  simp only [Nat.cast_one, one_mul] at h
  linarith

end DifferentialGeometry.CheegerGromovCompactness
