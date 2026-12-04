/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
-/

module

public import ReasLib.Analysis.Fourier.Bilateral
public import ReasLib.Analysis.Normed.Lp.CausalResolvent
public import ReasLib.Optimization.Proximal.Discounted
public import ReasLib.Optimization.Algorithms.ADMM.DiscountedSequence
public import Mathlib.Analysis.Real.Sqrt
import ReasLib.Analysis.Normed.Lp.SquaredNorm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bilateral coordinate energy for causal ADMM signals

Each coordinate of a square-summable two-block sequence extends by zero to a
bilateral complex ℓ² sequence. The extension respects real linear operations
and the one-step causal delay. The discounting identities relate this extension
to the weighted histories used in the supply sums.

Summing the squared bilateral norms over all coordinates and both blocks gives
the temporal sum of the two squared Euclidean block norms. This energy lies
between one and two times the squared temporal ℓ² norm formed with the maximum
of the two block norms at each time.
-/

@[expose] public section

open scoped BigOperators ENNReal
open ADMM.ConvergenceProof (coordinateSquare coordinateSquare_nonneg)

namespace ADMM.UnitCircle.Causal

/-- The coordinate square of a real Euclidean vector equals its squared norm. -/
theorem block_square_eq {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    coordinateSquare (WithLp.ofLp x) = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [coordinateSquare, dotProduct, pow_two]

/-- Each block of a temporal ℓ² sequence has summable coordinate squares. -/
theorem block_square_summable {m : ℕ} (v : ℕ → BlockVector m) (hv : Memℓp v 2)
    (b : Fin 2) : Summable (fun k ↦ coordinateSquare (WithLp.ofLp (v k b))) := by
  have hs : Summable (fun k ↦ ‖v k‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hv.summable (by norm_num)
  apply Summable.of_nonneg_of_le (fun k ↦ coordinateSquare_nonneg _) (fun k ↦ ?_) hs
  rw [block_square_eq]
  have h := norm_le_pi_norm (v k) b
  nlinarith [norm_nonneg (v k b), norm_nonneg (v k)]

/-- One coordinate of an already discounted real vector sequence, extended
by zero to bilateral complex Hilbert sequence space. -/
noncomputable def coordinateLp {m : ℕ} (v : ℕ → BlockVector m) (hv : Memℓp v 2)
    (b : Fin 2) (a : Fin m) : lp (fun _ : ℤ ↦ ℂ) 2 :=
  Supply.complexLp 1 (fun k ↦ WithLp.ofLp (v k b))
    (by simpa [Supply.timeWeight] using block_square_summable v hv b) a

/-- At a natural index, the bilateral coordinate is the original real coordinate cast to ℂ. -/
@[simp] theorem coordinateLp_nat {m : ℕ} (v : ℕ → BlockVector m) (hv : Memℓp v 2)
    (b : Fin 2) (a : Fin m) (k : ℕ) : coordinateLp v hv b a k = (v k b a : ℂ) := by
  simp [coordinateLp]

/-- The bilateral coordinate vanishes at every negative successor index. -/
@[simp] theorem coordinateLp_negSucc {m : ℕ} (v : ℕ → BlockVector m) (hv : Memℓp v 2)
    (b : Fin 2) (a : Fin m) (k : ℕ) :
    coordinateLp v hv b a (-(k + 1 : ℤ)) = 0 :=
  Supply.complexSequence_negSucc 1 (fun j ↦ WithLp.ofLp (v j b)) a k

/-- The true bilateral delay restricts to the zero-initial one-sided delay. -/
theorem coordinateLp_delay_nat {m : ℕ} (v : ℕ → BlockVector m) (hv : Memℓp v 2)
    (b : Fin 2) (a : Fin m) (k : ℕ) :
    Fourier.delay 1 (coordinateLp v hv b a) (k : ℤ) =
      ((delay (fun j ↦ v j b) k) a : ℂ) := by
  rw [Fourier.delay_apply]
  cases k with
  | zero =>
      change coordinateLp v hv b a (-((0 : ℕ) + 1 : ℤ)) = 0
      exact coordinateLp_negSucc v hv b a 0
  | succ k =>
      rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, coordinateLp_nat, delay_succ]

/-- The one-step bilateral delay of a zero-extended coordinate vanishes at every negative time. -/
theorem coordinateLp_delay_negSucc {m : ℕ} (v : ℕ → BlockVector m) (hv : Memℓp v 2)
    (b : Fin 2) (a : Fin m) (k : ℕ) :
    Fourier.delay 1 (coordinateLp v hv b a) (-(k + 1 : ℤ)) = 0 := by
  rw [Fourier.delay_apply, show -(k + 1 : ℤ) - 1 = -((k + 1 : ℕ) + 1 : ℤ) by omega]
  exact coordinateLp_negSucc v hv b a (k + 1)

/-- Each scalar coordinate of a temporal ℓ² sequence is square summable. -/
theorem summable_coordinate_sq {m : ℕ} (v : ℕ → BlockVector m) (hv : Memℓp v 2)
    (b : Fin 2) (a : Fin m) : Summable (fun k ↦ (v k b a) ^ 2) := by
  have h := Supply.summable_weighted_coordinate
    (α := 1) (x := fun k ↦ WithLp.ofLp (v k b))
    (by simpa [Supply.timeWeight] using block_square_summable v hv b) a
  simpa [Supply.timeWeight] using h

/-- Complexification and zero extension preserve each coordinate's squared
ℓ² norm, given by the sum of its real coordinate squares. -/
theorem coordinateLp_norm_sq {m : ℕ} (v : ℕ → BlockVector m) (hv : Memℓp v 2)
    (b : Fin 2) (a : Fin m) :
    ‖coordinateLp v hv b a‖ ^ 2 = ∑' k : ℕ, (v k b a) ^ 2 := by
  simpa only [coordinateLp, Supply.timeWeight, one_pow, one_mul] using
    Initialized.complexLp_norm_sq 1 (fun k ↦ WithLp.ofLp (v k b))
      (by simpa only [Initialized.SquareSummable, Supply.timeWeight, one_pow, one_mul]
          using block_square_summable v hv b) a

/-- The sum of the squared bilateral sequence norms used in Fourier analysis
equals the temporal sum of squared Euclidean norms of the selected block. -/
theorem coordinateLp_block_energy {m : ℕ} (v : ℕ → BlockVector m) (hv : Memℓp v 2)
    (b : Fin 2) :
    (∑ a : Fin m, ‖coordinateLp v hv b a‖ ^ 2) = ∑' k : ℕ, ‖v k b‖ ^ 2 := by
  simpa only [coordinateLp, Supply.timeWeight, one_pow, one_mul, block_square_eq] using
    Initialized.complexLp_coordinate_energy 1 (fun k ↦ WithLp.ofLp (v k b))
      (by simpa only [Initialized.SquareSummable, Supply.timeWeight, one_pow, one_mul]
          using block_square_summable v hv b)

/-- The total coordinate energy is the sum of squared bilateral ℓ² norms over both blocks and all coordinates. -/
noncomputable def coordinateEnergy {m : ℕ} (v : ℕ → BlockVector m) (hv : Memℓp v 2) : ℝ :=
  ∑ b : Fin 2, ∑ a : Fin m, ‖coordinateLp v hv b a‖ ^ 2

/-- The total coordinate energy equals the temporal sum of both squared Euclidean block norms. -/
theorem coordinateEnergy_eq {m : ℕ} (v : ℕ → BlockVector m) (hv : Memℓp v 2) :
    coordinateEnergy v hv = ∑' k : ℕ, (‖v k 0‖ ^ 2 + ‖v k 1‖ ^ 2) := by
  simp only [coordinateEnergy, Fin.sum_univ_two, coordinateLp_block_energy]
  have h0 : Summable (fun k ↦ ‖v k 0‖ ^ 2) := by
    simpa only [block_square_eq] using block_square_summable v hv 0
  have h1 : Summable (fun k ↦ ‖v k 1‖ ^ 2) := by
    simpa only [block_square_eq] using block_square_summable v hv 1
  exact (h0.tsum_add h1).symm

/-- The coordinate Hilbert energy used in Parseval and Cauchy--Schwarz lies
between the squared temporal maximum-block ℓ² norm and twice that square. -/
theorem coordinateEnergy_bounds {m : ℕ} (v : ℕ → BlockVector m) (hv : Memℓp v 2) :
    ‖(⟨v, hv⟩ : lp (fun _ : ℕ ↦ BlockVector m) 2)‖ ^ 2 ≤ coordinateEnergy v hv ∧
      coordinateEnergy v hv ≤ 2 * ‖(⟨v, hv⟩ : lp (fun _ : ℕ ↦ BlockVector m) 2)‖ ^ 2 := by
  have hfull : Summable (fun k ↦ ‖v k‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hv.summable (by norm_num)
  have h0 : Summable (fun k ↦ ‖v k 0‖ ^ 2) := by
    simpa only [block_square_eq] using block_square_summable v hv 0
  have h1 : Summable (fun k ↦ ‖v k 1‖ ^ 2) := by
    simpa only [block_square_eq] using block_square_summable v hv 1
  rw [coordinateEnergy_eq, lp.norm_sq_eq_tsum]
  constructor
  · apply hfull.tsum_le_tsum (fun k ↦ ?_) (h0.add h1)
    by_cases h : ‖v k 0‖ ≤ ‖v k 1‖
    · have hnorm : ‖v k‖ ≤ ‖v k 1‖ := by
        apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
        intro b
        fin_cases b
        · exact h
        · exact le_rfl
      nlinarith [norm_nonneg (v k), norm_nonneg (v k 1), sq_nonneg ‖v k 0‖]
    · have hnorm : ‖v k‖ ≤ ‖v k 0‖ := by
        apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
        intro b
        fin_cases b
        · exact le_rfl
        · exact le_of_not_ge h
      nlinarith [norm_nonneg (v k), norm_nonneg (v k 0), sq_nonneg ‖v k 1‖]
  · rw [← tsum_mul_left]
    apply (h0.add h1).tsum_le_tsum (fun k ↦ ?_) (hfull.mul_left 2)
    have ha := norm_le_pi_norm (v k) 0
    have hb := norm_le_pi_norm (v k) 1
    nlinarith [norm_nonneg (v k 0), norm_nonneg (v k 1), norm_nonneg (v k)]

/-- The square root of the coordinate energy lies between the temporal
maximum-block ℓ² norm and twice that norm, giving a rational factor for
disturbance estimates. -/
theorem coordinateEnergy_sqrt_bounds {m : ℕ} (v : ℕ → BlockVector m) (hv : Memℓp v 2) :
    ‖(⟨v, hv⟩ : lp (fun _ : ℕ ↦ BlockVector m) 2)‖ ≤ √(coordinateEnergy v hv) ∧
      √(coordinateEnergy v hv) ≤ 2 * ‖(⟨v, hv⟩ : lp (fun _ : ℕ ↦ BlockVector m) 2)‖ := by
  have h := coordinateEnergy_bounds v hv
  have he : 0 ≤ coordinateEnergy v hv := (sq_nonneg _).trans h.1
  have hs := Real.sq_sqrt he
  constructor <;> nlinarith [Real.sqrt_nonneg (coordinateEnergy v hv),
    norm_nonneg (⟨v, hv⟩ : lp (fun _ : ℕ ↦ BlockVector m) 2)]

end ADMM.UnitCircle.Causal
