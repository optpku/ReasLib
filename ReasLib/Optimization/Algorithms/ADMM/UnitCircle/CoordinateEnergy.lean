/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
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

/-- For a positive discount `α`, ℓ² membership at sampling time `k + 1`
with weights `α ^ (k + 1)` implies coordinate square summability of the
same shifted history with time weights `α ^ (2 * k)`. Removing the common
factor `α` gives the discount convention used in supply sums. -/
theorem squareSummable_of_discounted_succ_memℓp {m : ℕ} {α : ℝ} (hα : 0 < α)
    (x : ℕ → EuclideanSpace ℝ (Fin m))
    (hx : Memℓp (fun k ↦ α ^ (k + 1) • x (k + 1)) 2) :
    Initialized.SquareSummable α (fun k ↦ WithLp.ofLp (x (k + 1))) := by
  have hx0 : Memℓp (fun k ↦ α ^ k • x (k + 1)) 2 := by
    convert! hx.const_smul α⁻¹ using 1
    funext k
    simp only [Pi.smul_apply, smul_smul, pow_succ]
    rw [mul_comm (α ^ k) α, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
  have hs : Summable (fun k ↦ ‖α ^ k • x (k + 1)‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hx0.summable (by norm_num)
  apply hs.congr
  intro k
  rw [← block_square_eq]
  simp only [WithLp.ofLp_smul, Initialized.coordinateSquare_smul,
    Supply.timeWeight, ← pow_mul, Nat.mul_comm k 2]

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

/-- Weighted summability follows from an exact discounting identity and
already established vector `ℓ₂` membership. -/
theorem squareSummable_of_discount_eq {m : ℕ} (α : ℝ)
    (v : ℕ → BlockVector m) (hv : Memℓp v 2) (b : Fin 2)
    (x : ℕ → Fin m → ℝ) (h : ∀ k, α ^ k • x k = WithLp.ofLp (v k b)) :
    Initialized.SquareSummable α x := by
  apply (block_square_summable v hv b).congr
  intro k
  rw [← h k, Initialized.coordinateSquare_smul]
  simp only [Supply.timeWeight, ← pow_mul, Nat.mul_comm k 2]

/-- When discounting a real block signal gives a block of a temporal ℓ₂ sequence,
its scalar Fourier sequence is exactly the bilateral coordinate of that block. -/
theorem complexLp_of_discount_eq {m : ℕ} (α : ℝ)
    (v : ℕ → BlockVector m) (hv : Memℓp v 2) (b : Fin 2)
    (x : ℕ → Fin m → ℝ) (h : ∀ k, α ^ k • x k = WithLp.ofLp (v k b)) (a : Fin m) :
    Supply.complexLp α x (squareSummable_of_discount_eq α v hv b x h) a =
      coordinateLp v hv b a := by
  ext z
  cases z with
  | ofNat k =>
    change Supply.complexSequence α x a (k : ℤ) = coordinateLp v hv b a (k : ℤ)
    rw [Supply.complexSequence_nat, coordinateLp_nat]
    have hc := congrArg (fun t : Fin m → ℝ ↦ (t a : ℂ)) (h k)
    simpa only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul] using hc
  | negSucc k =>
    change Supply.complexSequence α x a (-(k + 1 : ℤ)) =
      coordinateLp v hv b a (-(k + 1 : ℤ))
    rw [Supply.complexSequence_negSucc, coordinateLp_negSucc]

/-- Bilateral coordinate extraction commutes with subtraction of two square-summable signals. -/
theorem coordinateLp_sub {m : ℕ} (v y : ℕ → BlockVector m)
    (hv : Memℓp v 2) (hy : Memℓp y 2) (b : Fin 2) (a : Fin m) :
    coordinateLp (v - y) (hv.sub hy) b a = coordinateLp v hv b a - coordinateLp y hy b a := by
  ext z
  change coordinateLp (v - y) (hv.sub hy) b a z = coordinateLp v hv b a z - coordinateLp y hy b a z
  cases z with
  | ofNat k => simp [Complex.ofReal_sub]
  | negSucc k =>
    change coordinateLp (v - y) (hv.sub hy) b a (-(k + 1 : ℤ)) =
      coordinateLp v hv b a (-(k + 1 : ℤ)) - coordinateLp y hy b a (-(k + 1 : ℤ))
    rw [coordinateLp_negSucc, coordinateLp_negSucc, coordinateLp_negSucc, sub_self]

/-- Coordinate zero extension commutes exactly with real vector addition. -/
theorem coordinateLp_add {m : ℕ} (v w : ℕ → BlockVector m)
    (hv : Memℓp v 2) (hw : Memℓp w 2) (b : Fin 2) (a : Fin m) :
    coordinateLp (v + w) (hv.add hw) b a = coordinateLp v hv b a + coordinateLp w hw b a := by
  ext k
  cases k with
  | ofNat k => simp [Complex.ofReal_add]
  | negSucc k =>
      change coordinateLp (v + w) (hv.add hw) b a (-(k + 1 : ℤ)) =
        coordinateLp v hv b a (-(k + 1 : ℤ)) + coordinateLp w hw b a (-(k + 1 : ℤ))
      simp only [coordinateLp_negSucc, zero_add]

/-- Coordinate zero extension commutes with real scalar multiplication. -/
theorem coordinateLp_smul {m : ℕ} (v : ℕ → BlockVector m)
    (hv : Memℓp v 2) (r : ℝ) (b : Fin 2) (a : Fin m) :
    coordinateLp (r • v) (hv.const_smul r) b a = (r : ℂ) • coordinateLp v hv b a := by
  ext k
  change coordinateLp (r • v) (hv.const_smul r) b a k =
    (r : ℂ) * coordinateLp v hv b a k
  cases k with
  | ofNat k => simp [Complex.ofReal_mul]
  | negSucc k =>
      change coordinateLp (r • v) (hv.const_smul r) b a (-(k + 1 : ℤ)) =
        (r : ℂ) * coordinateLp v hv b a (-(k + 1 : ℤ))
      simp only [coordinateLp_negSucc, mul_zero]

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
