/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ProximalGradient.Block
public import ReasLib.Algebra.Group.BlockUpdate
import Mathlib.Data.EReal.BigOperators
import ReasLib.Optimization.Algorithms.ProximalGradient.BlockDescent
import Mathlib.Tactic.GCongr

/-!
# Cyclic block proximal-gradient iteration

An inner stage updates one coordinate, and an outer iterate is obtained after a full
sweep in cyclic order. The stage displacements have disjoint block support, so the
squared norm of the full displacement in the Hilbert product is the sum of the squared
stage displacements.

The updates preserve the effective domain of the separable penalty. Summing the one-block
decreases gives sufficient decrease across a sweep and bounds its displacement and block
residuals in terms of the objective drop.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 11.
-/

@[expose] public section

noncomputable section

universe v

open scoped BlockUpdate

section

section

variable {p : ℕ} {Ei : Fin p → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]
variable [∀ i, ProperSpace (Ei i)]

variable {f : ((i : Fin p) → Ei i) → EReal} {g : (i : Fin p) → Ei i → EReal}
variable {block_gradient : (i : Fin p) → ((j : Fin p) → Ei j) → Ei i}
variable {XStar : Set ((i : Fin p) → Ei i)} {FOpt : ℝ}
variable {Lf : NNReal} {Li : (i : Fin p) → PosReal}

/-- Starting from an outer iterate `x^k`, the inner stage `x^{k,i}` of the cyclic block
proximal-gradient method is obtained by successively applying the first `min i p` one-block
updates in cyclic order. -/
def cyclic_block_proximal_gradient_inner_iterate
    (hproblem : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
    (xk : (i : Fin p) → Ei i) (i : ℕ) : (j : Fin p) → Ei j :=
  Fin.foldl (min i p)
    (fun x j ↦
      let i' : Fin p := Fin.castLE (Nat.min_le_right i p) j
      let xi' : Ei i' := hproblem.prox_point (Li i') i' x
      block_coordinate_update x i' (xi' - x i'))
    xk

/-- For an initial point in the interior of the effective domain, this recursive sequence
starts at that point and advances each step by a full cycle of block updates. -/
def cyclic_block_proximal_gradient_method
    (hproblem : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
    (x0 : interior (effective_domain f)) : ℕ → ((i : Fin p) → Ei i)
  | 0 => x0
  | k + 1 =>
      cyclic_block_proximal_gradient_inner_iterate hproblem
        (cyclic_block_proximal_gradient_method hproblem x0 k) p

section

variable (hproblem : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
variable (x0 : interior (effective_domain f))

/-- The initial inner stage of a CBPG cycle is the current outer iterate. -/
@[simp] theorem cyclic_block_proximal_gradient_inner_iterate_zero
    (xk : (i : Fin p) → Ei i) :
    cyclic_block_proximal_gradient_inner_iterate hproblem xk 0 = xk := by
  simp [cyclic_block_proximal_gradient_inner_iterate]

/-- The prefix fold of length `i` agrees with the inner iterate at stage `i`. -/
lemma cyclic_block_proximal_gradient_prefix_fold_eq_inner_iterate
    (xk : (i : Fin p) → Ei i) {i : ℕ} (hi : i < p) :
    Fin.foldl i
      (fun x j ↦
        let i' : Fin p := j.castSucc.castLE (Nat.succ_le_of_lt hi)
        let xi' : Ei i' := hproblem.prox_point (Li i') i' x
        block_coordinate_update x i' (xi' - x i'))
      xk =
    cyclic_block_proximal_gradient_inner_iterate hproblem xk i := by
    calc
    Fin.foldl i
        (fun x j ↦
          let i' : Fin p := j.castSucc.castLE (Nat.succ_le_of_lt hi)
          let xi' : Ei i' := hproblem.prox_point (Li i') i' x
          block_coordinate_update x i' (xi' - x i'))
        xk =
      Fin.foldl i
        (fun x j ↦
          let i' : Fin p := Fin.castLE (Nat.le_of_lt hi) j
          let xi' : Ei i' := hproblem.prox_point (Li i') i' x
          block_coordinate_update x i' (xi' - x i'))
        xk := by
      congr with x j
    _ =
      cyclic_block_proximal_gradient_inner_iterate hproblem xk i := by
      simpa [cyclic_block_proximal_gradient_inner_iterate] using!
        congrArg (fun F => F xk) <|
          (Fin.foldl_congr
            (w := Nat.min_eq_left (Nat.le_of_lt hi))
            (f := fun x j ↦
              let i' : Fin p := Fin.castLE (Nat.min_le_right i p) j
              let xi' : Ei i' := hproblem.prox_point (Li i') i' x
              block_coordinate_update x i' (xi' - x i'))).symm

/-- The final index selected by the `(i + 1)`-stage fold is the block
`⟨i, hi⟩`. -/
lemma cyclic_block_proximal_gradient_last_cast_eq
    {i : ℕ} (hi : i < p) :
    Fin.castLE (Nat.succ_le_of_lt hi) (Fin.last i) = (⟨i, hi⟩ : Fin p) := by
  -- The last element of `Fin (i + 1)` has value `i`, so the cast lands in the expected block.
  rfl

/-- Advancing one inner stage applies the one-block update in the next cyclic block. -/
theorem cyclic_block_proximal_gradient_inner_iterate_succ
    (xk : (i : Fin p) → Ei i) {i : ℕ} (hi : i < p) :
    let i' : Fin p := ⟨i, hi⟩
    let x' := cyclic_block_proximal_gradient_inner_iterate hproblem xk i
    let xi' : Ei i' := hproblem.prox_point (Li i') i' x'
    cyclic_block_proximal_gradient_inner_iterate hproblem xk (i + 1) =
      x' + 𝒰[i'] (xi' - x' i') := by
  have hsucc :
      cyclic_block_proximal_gradient_inner_iterate hproblem xk (i + 1) =
        Fin.foldl (i + 1)
          (fun x j ↦
            let i' : Fin p := Fin.castLE (Nat.succ_le_of_lt hi) j
            let xi' : Ei i' := hproblem.prox_point (Li i') i' x
            block_coordinate_update x i' (xi' - x i'))
          xk := by
      simpa [cyclic_block_proximal_gradient_inner_iterate] using!
      congrArg (fun F => F xk) <|
        (Fin.foldl_congr
          (w := Nat.min_eq_left (Nat.succ_le_of_lt hi))
          (f := fun x j ↦
            let i' : Fin p := Fin.castLE (Nat.min_le_right (i + 1) p) j
            let xi' : Ei i' := hproblem.prox_point (Li i') i' x
            block_coordinate_update x i' (xi' - x i')))
  rw [hsucc, Fin.foldl_succ_last,
    cyclic_block_proximal_gradient_prefix_fold_eq_inner_iterate
      (hproblem := hproblem) (Li := Li) xk hi,
    cyclic_block_proximal_gradient_last_cast_eq (p := p) hi]
  rfl

/-- The outer sequence starts at the prescribed initial point. -/
@[simp] theorem cyclic_block_proximal_gradient_method_zero :
    cyclic_block_proximal_gradient_method hproblem x0 0 = x0 :=
  rfl

/-- At each outer iteration, the initial inner stage agrees with the current outer iterate. -/
@[simp] theorem cyclic_block_proximal_gradient_method_inner_zero (k : ℕ) :
    cyclic_block_proximal_gradient_inner_iterate hproblem (cyclic_block_proximal_gradient_method hproblem x0 k) 0 =
      cyclic_block_proximal_gradient_method hproblem x0 k := by
  simp

/-- For `i < p`, the next inner stage applies the prox-gradient update in block `⟨i, hi⟩`. -/
theorem cyclic_block_proximal_gradient_method_inner_succ
    (k : ℕ) {i : ℕ} (hi : i < p) :
    let i' : Fin p := ⟨i, hi⟩
    let xi' : Ei i' := hproblem.prox_point (Li i') i'
      (cyclic_block_proximal_gradient_inner_iterate hproblem
        (cyclic_block_proximal_gradient_method hproblem x0 k) i)
    cyclic_block_proximal_gradient_inner_iterate hproblem
        (cyclic_block_proximal_gradient_method hproblem x0 k) (i + 1) =
      (cyclic_block_proximal_gradient_inner_iterate hproblem
        (cyclic_block_proximal_gradient_method hproblem x0 k) i) +
        𝒰[i'] (xi' - (cyclic_block_proximal_gradient_inner_iterate hproblem
          (cyclic_block_proximal_gradient_method hproblem x0 k) i) i') := by
  simpa using
    cyclic_block_proximal_gradient_inner_iterate_succ hproblem
      (cyclic_block_proximal_gradient_method hproblem x0 k) hi

/-- Each outer iterate is the terminal inner stage of the preceding full block cycle. -/
theorem cyclic_block_proximal_gradient_method_succ (k : ℕ) :
    cyclic_block_proximal_gradient_method hproblem x0 (k + 1) =
      cyclic_block_proximal_gradient_inner_iterate hproblem
        (cyclic_block_proximal_gradient_method hproblem x0 k) p :=
  rfl

end

end

universe u

open scoped BigOperators

section

variable {ι : Type u} [Fintype ι] [Nonempty ι]

/-- The minimum block Lipschitz constant `L_min = min_i L_i` of a nonempty finite block family
`i ↦ L_i`. -/
def cbpg_min_block_stepsize (Li : ι → PosReal) : PosReal :=
  Finset.univ.inf' Finset.univ_nonempty Li

/-- The maximum block Lipschitz constant `L_max = max_i L_i` of a nonempty finite block family
`i ↦ L_i`. -/
def cbpg_max_block_stepsize (Li : ι → PosReal) : PosReal :=
  Finset.univ.sup' Finset.univ_nonempty Li

/-- Expanding `cbpg_max_block_stepsize` yields the finite maximum of the block constants
`i ↦ L_i`. -/
theorem cbpg_max_block_stepsize_def (Li : ι → PosReal) :
    cbpg_max_block_stepsize Li =
      Finset.univ.sup' Finset.univ_nonempty Li :=
  rfl

end

section

variable {p : ℕ} [Nonempty (Fin p)]

/-- The coefficient for cyclic block proximal-gradient decrease, formed from the ambient
smoothness constant `Lf` and the minimum and maximum positive block parameters in `Li`. -/
def cbpg_sufficient_decrease_constant (Lf : NNReal) (Li : (i : Fin p) → PosReal) : ℝ :=
  ((cbpg_min_block_stepsize Li : PosReal) : ℝ) /
    (2 *
      (((Lf : ℝ) + 2 * ((cbpg_max_block_stepsize Li : PosReal) : ℝ) +
            Real.sqrt
              (((cbpg_min_block_stepsize Li : PosReal) : ℝ) *
                ((cbpg_max_block_stepsize Li : PosReal) : ℝ))) ^
        (2 : ℕ)))

/-- Expanding `cbpg_sufficient_decrease_constant` yields the cyclic coefficient
`L_min / (2 (L_f + 2 L_max + sqrt (L_min L_max))^2)` with the canonical finite-step constants
`L_min = cbpg_min_block_stepsize Li` and `L_max = cbpg_max_block_stepsize Li`. -/
@[simp] theorem cbpg_sufficient_decrease_constant_def
    (Lf : NNReal) (Li : (i : Fin p) → PosReal) :
    cbpg_sufficient_decrease_constant Lf Li =
      ((cbpg_min_block_stepsize Li : PosReal) : ℝ) /
        (2 *
          (((Lf : ℝ) + 2 * ((cbpg_max_block_stepsize Li : PosReal) : ℝ) +
                Real.sqrt
                  (((cbpg_min_block_stepsize Li : PosReal) : ℝ) *
                    ((cbpg_max_block_stepsize Li : PosReal) : ℝ))) ^
            (2 : ℕ))) :=
  rfl

end

section

variable {p : ℕ}
variable [Nonempty (Fin p)]

/-- For a nonempty family of `p` positive block constants `Li`, the quadratic-gap coefficient
is `L_min / (2 p (L_f + L_max)^2 R^2)`, where `L_f` is the nonnegative smoothness
constant, `L_min` and `L_max` are the extrema of `Li`, and `R` is a positive radius. -/
def cbpg_quadratic_gap_constant
    (Lf : NNReal) (Li : Fin p → PosReal) (R : PosReal) : ℝ :=
  ((cbpg_min_block_stepsize Li : PosReal) : ℝ) /
    (2 * (p : ℝ) *
      (((Lf : ℝ) + ((cbpg_max_block_stepsize Li : PosReal) : ℝ)) ^ (2 : ℕ)) *
      ((R : ℝ) ^ (2 : ℕ)))

/-- The quadratic-gap coefficient unfolds to `L_min / (2 p (L_f + L_max)^2 R^2)`
with `L_min = cbpg_min_block_stepsize Li` and `L_max = cbpg_max_block_stepsize Li`. -/
@[simp] theorem cbpg_quadratic_gap_constant_def
    (Lf : NNReal) (Li : Fin p → PosReal) (R : PosReal) :
    cbpg_quadratic_gap_constant Lf Li R =
      ((cbpg_min_block_stepsize Li : PosReal) : ℝ) /
        (2 * (p : ℝ) *
          (((Lf : ℝ) + ((cbpg_max_block_stepsize Li : PosReal) : ℝ)) ^
            (2 : ℕ)) *
          ((R : ℝ) ^ (2 : ℕ))) :=
  rfl

end

section

variable {p : ℕ}
variable [Nonempty (Fin p)]
variable {X : Type u} [NormedAddCommGroup X]
variable {Lf : NNReal} {Li : Fin p → PosReal}
variable {F : X → EReal} {x : ℕ → X} {FOpt : ℝ}

/-- The squared gap between the real part of `F (x (k + 1))` and `FOpt` is bounded
above by `p (L_f + L_max)^2 R_α^2` times the squared norm of the step from `x k`
to `x (k + 1)`. Here `L_max` is the maximum block constant in `Li`. -/
def cbpgObjectiveGapSqBound
    (Lf : NNReal) (Li : Fin p → PosReal) (Rα : PosReal)
    (F : X → EReal) (x : ℕ → X) (FOpt : ℝ) (k : ℕ) : Prop :=
  (((F (x (k + 1))).toReal - FOpt) ^ (2 : ℕ)) ≤
    ((p : ℝ) *
      (((Lf : ℝ) + ((cbpg_max_block_stepsize Li : PosReal) : ℝ)) ^ (2 : ℕ)) *
      ((Rα : ℝ) ^ (2 : ℕ)) *
      (‖x k - x (k + 1)‖ ^ (2 : ℕ)))

/-- The extended-real decrease of `F` from `x k` to `x (k + 1)` is at least
`L_min / 2` times the squared norm of the step, where `L_min` is the minimum
block constant in `Li`. -/
def cbpgStepDecreaseBound
    (Li : Fin p → PosReal) (F : X → EReal) (x : ℕ → X) (k : ℕ) : Prop :=
  (((((cbpg_min_block_stepsize Li : PosReal) : ℝ) / 2) *
      (‖x k - x (k + 1)‖ ^ (2 : ℕ)) : ℝ) : EReal) ≤
    (F (x k) - F (x (k + 1)))

/-- The denominator of the quadratic-gap coefficient is positive for a nonempty
family of positive block constants, a nonnegative smoothness constant, and a positive radius. -/
private lemma cbpgQuadraticGapDenominatorPos
    (Rα : PosReal) :
    0 <
      2 * (p : ℝ) *
        (((Lf : ℝ) + ((cbpg_max_block_stepsize Li : PosReal) : ℝ)) ^ (2 : ℕ)) *
        ((Rα : ℝ) ^ (2 : ℕ)) := by
  obtain ⟨i⟩ := ‹Nonempty (Fin p)›
  -- A witness of `Fin p` turns the nonempty-block hypothesis into `0 < p`.
  have hp_pos : 0 < (p : ℝ) := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le i.1) i.2)
  -- The smoothness and radius factors are nonnegative/positive by construction.
  have hLf_nonneg : 0 ≤ (Lf : ℝ) := by
    exact_mod_cast Lf.2
  have hmax_pos : 0 < ((cbpg_max_block_stepsize Li : PosReal) : ℝ) :=
    PosReal.coe_pos (cbpg_max_block_stepsize Li)
  have hsum_pos :
      0 < (Lf : ℝ) + ((cbpg_max_block_stepsize Li : PosReal) : ℝ) :=
    add_pos_of_nonneg_of_pos hLf_nonneg hmax_pos
  have hsum_sq_pos :
      0 <
        (((Lf : ℝ) + ((cbpg_max_block_stepsize Li : PosReal) : ℝ)) ^ (2 : ℕ)) := by
    positivity
  have hR_sq_pos : 0 < ((Rα : ℝ) ^ (2 : ℕ)) := by
    have hR_pos : 0 < (Rα : ℝ) := PosReal.coe_pos Rα
    nlinarith [sq_pos_of_pos hR_pos]
  -- Combining the positive factors gives the desired denominator positivity.
  have hfront_pos : 0 < 2 * (p : ℝ) := by
    positivity
  have hleft_pos :
      0 <
        2 * (p : ℝ) *
          (((Lf : ℝ) + ((cbpg_max_block_stepsize Li : PosReal) : ℝ)) ^ (2 : ℕ)) :=
    mul_pos hfront_pos hsum_sq_pos
  exact mul_pos hleft_pos hR_sq_pos

/-- The quadratic-gap coefficient is strictly positive for a nonempty family of positive
block constants, a nonnegative smoothness constant, and a positive radius. -/
theorem cbpg_quadratic_gap_constant_pos (Rα : PosReal) :
    0 < cbpg_quadratic_gap_constant Lf Li Rα := by
  rw [cbpg_quadratic_gap_constant_def]
  exact div_pos (PosReal.coe_pos (cbpg_min_block_stepsize Li))
    (cbpgQuadraticGapDenominatorPos (Lf := Lf) (Li := Li) Rα)

/-- The quadratic-gap coefficient is nonnegative for a nonempty family of positive
block constants, a nonnegative smoothness constant, and a positive radius. -/
private lemma cbpgQuadraticGapConstantNonneg
    (Rα : PosReal) :
    0 ≤ cbpg_quadratic_gap_constant Lf Li Rα := by
  -- The coefficient is a positive numerator divided by the positive denominator above.
  rw [cbpg_quadratic_gap_constant_def]
  exact div_nonneg
    (le_of_lt (PosReal.coe_pos (cbpg_min_block_stepsize Li)))
    (le_of_lt (cbpgQuadraticGapDenominatorPos (Lf := Lf) (Li := Li) Rα))

/-- The squared objective-gap bound implies that scaling the squared gap by the
quadratic-gap coefficient bounds it above by `L_min / 2` times the squared step norm. -/
private lemma cbpgQuadraticGapRealBound
    (Rα : PosReal) (k : ℕ)
    (hGapSq : cbpgObjectiveGapSqBound Lf Li Rα F x FOpt k) :
    cbpg_quadratic_gap_constant Lf Li Rα *
        (((F (x (k + 1))).toReal - FOpt) ^ (2 : ℕ)) ≤
      (((cbpg_min_block_stepsize Li : PosReal) : ℝ) / 2) *
        (‖x k - x (k + 1)‖ ^ (2 : ℕ)) := by
  let A : ℝ :=
    (p : ℝ) *
      (((Lf : ℝ) + ((cbpg_max_block_stepsize Li : PosReal) : ℝ)) ^ (2 : ℕ)) *
      ((Rα : ℝ) ^ (2 : ℕ))
  let c : ℝ := cbpg_quadratic_gap_constant Lf Li Rα
  let m : ℝ := ((cbpg_min_block_stepsize Li : PosReal) : ℝ)
  let n : ℝ := ‖x k - x (k + 1)‖ ^ (2 : ℕ)
  -- First rewrite the source inequality in terms of the condensed scalar `A`.
  have hGapSq' :
      (((F (x (k + 1))).toReal - FOpt) ^ (2 : ℕ)) ≤ A * n := by
    simpa [cbpgObjectiveGapSqBound, A, n, mul_assoc] using hGapSq
  -- The denominator is `2 * A`, so positivity of the denominator gives `A > 0`.
  have htwoA_pos : 0 < 2 * A := by
    simpa [A, mul_assoc] using
      cbpgQuadraticGapDenominatorPos (Lf := Lf) (Li := Li) Rα
  have htwo_pos : 0 < (2 : ℝ) := by
    norm_num
  have hA_pos : 0 < A := by
    nlinarith
  have hA_ne : A ≠ 0 := hA_pos.ne'
  -- Scale the quadratic-gap estimate by the nonnegative coefficient.
  have hscaled :
      c * (((F (x (k + 1))).toReal - FOpt) ^ (2 : ℕ)) ≤ c * (A * n) := by
    exact mul_le_mul_of_nonneg_left hGapSq'
      (cbpgQuadraticGapConstantNonneg (Lf := Lf) (Li := Li) Rα)
  -- Then cancel the common factor `A` in the scaled right-hand side.
  have hcancel : c * (A * n) = (m / 2) * n := by
    calc
      c * (A * n) = ((m / (2 * A)) * A) * n := by
        simp [A, c, m, cbpg_quadratic_gap_constant_def, mul_assoc]
      _ = (((m * A) / (2 * A)) * n) := by
        rw [div_mul_eq_mul_div]
      _ = (m / 2) * n := by
        rw [mul_div_mul_right _ _ hA_ne]
  rw [hcancel] at hscaled
  simpa [c, m] using hscaled

/-- If the squared objective-gap bound and the sufficient-decrease bound hold at step `k`,
then `F (x k) - F (x (k + 1))` is at least the quadratic-gap coefficient times the squared
gap between `(F (x (k + 1))).toReal` and `FOpt`, with the product coerced to `EReal`. -/
theorem cbpg_step_decrease_ge_sq_objective_gap
    (Rα : PosReal) (k : ℕ)
    (hGapSq : cbpgObjectiveGapSqBound Lf Li Rα F x FOpt k)
    (hStep : cbpgStepDecreaseBound Li F x k) :
    F (x k) - F (x (k + 1)) ≥
      ((cbpg_quadratic_gap_constant Lf Li Rα *
          (((F (x (k + 1))).toReal - FOpt) ^ (2 : ℕ)) : ℝ) : EReal) := by
  -- Use the real bound before transporting the comparison to `EReal`.
  have hreal :
      cbpg_quadratic_gap_constant Lf Li Rα *
          (((F (x (k + 1))).toReal - FOpt) ^ (2 : ℕ)) ≤
        (((cbpg_min_block_stepsize Li : PosReal) : ℝ) / 2) *
          (‖x k - x (k + 1)‖ ^ (2 : ℕ)) :=
    cbpgQuadraticGapRealBound (Lf := Lf) (Li := Li) (F := F) (x := x)
      (FOpt := FOpt) Rα k hGapSq
  let lhs : ℝ :=
    cbpg_quadratic_gap_constant Lf Li Rα *
      (((F (x (k + 1))).toReal - FOpt) ^ (2 : ℕ))
  let rhs : ℝ :=
    (((cbpg_min_block_stepsize Li : PosReal) : ℝ) / 2) *
      (‖x k - x (k + 1)‖ ^ (2 : ℕ))
  -- Transport the real comparison into `EReal` and compose it with sufficient decrease.
  have hereal : (lhs : EReal) ≤ (rhs : EReal) := by
    exact EReal.coe_le_coe hreal
  simpa [lhs, rhs] using hereal.trans hStep

end

section

variable {p : ℕ} {Ei : Fin p → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]
variable [∀ i, ProperSpace (Ei i)]

variable {f : ((i : Fin p) → Ei i) → EReal} {g : (i : Fin p) → Ei i → EReal}
variable {block_gradient : (i : Fin p) → ((j : Fin p) → Ei j) → Ei i}
variable {XStar : Set ((i : Fin p) → Ei i)} {FOpt : ℝ}
variable {Lf : NNReal} {Li : (i : Fin p) → PosReal}

variable (hproblem : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
variable (x0 : effective_domain (separableSum g))

/-- A single auxiliary CBPG step changes only its active block in the raw
product coordinates. -/
lemma cbpg_stage_difference_single
    (k : ℕ) (j : Fin p) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
    stage k j.1 - stage k (j.1 + 1) =
      Pi.single j ((stage k j.1) j - (stage k (j.1 + 1)) j) := by
  intro outer stage
  have hsucc :
      stage k (j.1 + 1) =
        block_coordinate_update
          (stage k j.1)
          j
          (hproblem.toIsBlockProximalGradientProblem.prox_point (Li j) j (stage k j.1) -
            (stage k j.1) j) := by
    -- The next auxiliary stage is exactly the owner one-block update in block `j`.
    simpa [block_coordinate_update] using
      cyclic_block_proximal_gradient_method_inner_succ hproblem
        (hproblem.interior_effective_domain_point x0) k j.2
  -- Coordinatewise, only the active block contributes to the stage difference.
  rw [hsucc]
  ext i
  by_cases hij : i = j
  · subst i
    simp [block_coordinate_update]
  · simp [block_coordinate_update, hij]

/-- The raw-product norm of one auxiliary step is exactly the norm of its
updated block difference. -/
lemma cbpg_auxiliary_step_norm_eq_block_norm
    (k : ℕ) (j : Fin p) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
    ‖stage k j.1 - stage k (j.1 + 1)‖ =
      ‖(stage k j.1) j - (stage k (j.1 + 1)) j‖ := by
  intro outer stage
  -- A singleton raw-product vector has norm equal to the norm of its active entry.
  rw [cbpg_stage_difference_single hproblem x0 k j]
  simpa using (Pi.norm_single ((stage k j.1) j - (stage k (j.1 + 1)) j))

/-- After transporting to the canonical `PiLp` product, a single auxiliary
step is still supported on only its active block. -/
lemma cbpg_stage_difference_toPiLp_single
    (k : ℕ) (j : Fin p) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
    let toPiLp := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm
    toPiLp (stage k j.1) - toPiLp (stage k (j.1 + 1)) =
      PiLp.single (2 : ENNReal) j ((stage k j.1) j - (stage k (j.1 + 1)) j) := by
  intro outer stage toPiLp
  -- Linear transport preserves the single-block support of the raw displacement.
  rw [← map_sub]
  rw [cbpg_stage_difference_single hproblem x0 k j]
  exact PiLp.toLp_single _ _ _

/-- If the outer iterate `x^k` lies in the effective domain, then every
auxiliary inner stage `x^{k,m}` with `m ≤ p` also lies in the effective domain. -/
lemma cbpg_auxiliary_iterate_mem_effective_domain_of_outer_iterate
    (k : ℕ)
    (hxk : (cyclic_block_proximal_gradient_method hproblem
        (hproblem.interior_effective_domain_point x0) k) ∈ effective_domain (separableSum g))
    (m : ℕ) (hm : m ≤ p) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
    stage k m ∈ effective_domain (separableSum g) := by
  intro outer stage
  induction m with
  | zero =>
      -- The zeroth inner stage is the current outer iterate itself.
      simpa [stage, outer] using hxk
  | succ m ihm =>
      have hm_lt : m < p := Nat.lt_of_succ_le hm
      have hm_le : m ≤ p := Nat.le_of_lt hm_lt
      let jm : Fin p := ⟨m, hm_lt⟩
      let xm : effective_domain (separableSum g) :=
        ⟨stage k m, ihm hm_le⟩
      have hsucc :
          stage k (m + 1) =
            block_coordinate_update
              (stage k m)
              jm
              (hproblem.toIsBlockProximalGradientProblem.prox_point (Li jm) jm (stage k m) -
                (stage k m) jm) := by
        -- The successor inner stage is exactly the owner one-block prox update.
        simpa [block_coordinate_update] using
          cyclic_block_proximal_gradient_method_inner_succ hproblem
            (hproblem.interior_effective_domain_point x0) k hm_lt
      have hnext :
          block_coordinate_update
              (stage k m)
              jm
              (hproblem.toIsBlockProximalGradientProblem.prox_point (Li jm) jm (stage k m) -
                (stage k m) jm) ∈
            effective_domain (separableSum g) := by
        -- Domain membership propagates through one owner-level prox update.
        simpa [xm] using
          hproblem.block_coordinate_update_prox_point_mem_effective_domain
            (Li jm)
            xm
            jm
      rw [hsucc]
      exact hnext

/-- Every auxiliary iterate `x^{k,m}` with `m ≤ p` stays in the effective
domain of the block-separable regularizer. -/
lemma cbpg_auxiliary_iterate_mem_effective_domain
    (k : ℕ) (m : ℕ) (hm : m ≤ p) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
    stage k m ∈ effective_domain (separableSum g) := by
  intro outer stage
  induction k generalizing m with
  | zero =>
      have hx0 : outer 0 ∈ effective_domain (separableSum g) := by
        -- The initial outer iterate is the given starting point in the effective domain.
        simp [outer, x0.2]
      exact
        cbpg_auxiliary_iterate_mem_effective_domain_of_outer_iterate
          hproblem
          x0
          0
          hx0
          m
          hm
  | succ k ih =>
      have hxsucc : outer (k + 1) ∈ effective_domain (separableSum g) := by
        -- The next outer iterate is the terminal inner stage of the previous cycle.
        simpa only [outer, stage, cyclic_block_proximal_gradient_method_succ] using
          ih p (Nat.le_refl _)
      exact
        cbpg_auxiliary_iterate_mem_effective_domain_of_outer_iterate
          hproblem
          x0
          (k + 1)
          hxsucc
          m
          hm

/-- The transported outer-step difference is the telescoping sum of the
transported auxiliary stage differences. -/
lemma cbpg_outer_step_toPiLp_eq_sum_stage_differences
    (k : ℕ) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
    let toPiLp := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm
    toPiLp (outer k) - toPiLp (outer (k + 1)) =
      Finset.sum (Finset.range p) (fun n ↦ toPiLp (stage k n) - toPiLp (stage k (n + 1))) := by
  intro outer stage toPiLp
  rw [Finset.sum_range_sub']
  simp only [stage, outer, cyclic_block_proximal_gradient_method_inner_zero,
    cyclic_block_proximal_gradient_method_succ]

/-- The squared `PiLp` norm of one outer CBPG step is the sum of the
squared norms of the auxiliary one-block steps. -/
lemma cbpg_outer_step_sq_norm_eq_sum_auxiliary_sq_norm
    (k : ℕ) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
    let toPiLp := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm
    ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ^ (2 : ℕ) =
      Finset.sum Finset.univ (fun j : Fin p ↦ ‖stage k j.1 - stage k (j.1 + 1)‖ ^ (2 : ℕ)) := by
  intro outer stage toPiLp
  have hsum_single :
      Finset.sum (Finset.range p) (fun n ↦ toPiLp (stage k n) - toPiLp (stage k (n + 1))) =
        Finset.sum Finset.univ
          (fun j : Fin p ↦
            PiLp.single (2 : ENNReal) j ((stage k j.1) j - (stage k (j.1 + 1)) j)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl ?_
    intro j hj
    exact cbpg_stage_difference_toPiLp_single hproblem x0 k j
  have hcoord (i : Fin p) :
      (Finset.sum Finset.univ
          (fun j : Fin p ↦
            PiLp.single (2 : ENNReal) j ((stage k j.1) j - (stage k (j.1 + 1)) j))) i =
        (stage k i.1) i - (stage k (i.1 + 1)) i := by
    let proj : PiLp (2 : ENNReal) Ei →ₗ[ℝ] Ei i := PiLp.projₗ (2 : ENNReal) Ei i
    change proj (Finset.sum Finset.univ _) = _
    rw [map_sum, Finset.sum_eq_single i]
    · simp [proj]
    · intro j _ hji
      simp [proj, hji]
    · simp
  -- Rewrite the outer step as a sum of singleton-supported `PiLp` vectors, then expand the
  -- `L²` norm coordinatewise.
  calc
    ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ^ (2 : ℕ) =
        ‖Finset.sum Finset.univ
            (fun j : Fin p ↦
              PiLp.single (2 : ENNReal) j ((stage k j.1) j - (stage k (j.1 + 1)) j))‖ ^ (2 : ℕ) := by
      rw [cbpg_outer_step_toPiLp_eq_sum_stage_differences, hsum_single]
    _ =
        Finset.sum Finset.univ
          (fun j : Fin p ↦ ‖(stage k j.1) j - (stage k (j.1 + 1)) j‖ ^ (2 : ℕ)) := by
      simpa only [hcoord] using
        (PiLp.norm_sq_eq_of_L2
          (fun i : Fin p ↦ Ei i)
          (Finset.sum Finset.univ
            (fun j : Fin p ↦
              PiLp.single (2 : ENNReal) j ((stage k j.1) j - (stage k (j.1 + 1)) j))))
    _ =
        Finset.sum Finset.univ
          (fun j : Fin p ↦ ‖stage k j.1 - stage k (j.1 + 1)‖ ^ (2 : ℕ)) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [cbpg_auxiliary_step_norm_eq_block_norm]

/-- The objective decrease across one cyclic block update is bounded below by the
squared block gradient mapping scaled by `1 / (2 L_j)`:
`F(x^{k,j}) - F(x^{k,j+1}) ≥ (1 / (2 L_j)) ‖G_{L_j}^j(x^{k,j})‖^2`. -/
theorem cbpg_auxiliary_sufficient_decrease_gradient_mapping
    (k : ℕ) (j : Fin p) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
    let F := f + separableSum g
    F (stage k j.1) - F (stage k (j.1 + 1)) ≥
      ((((1 : ℝ) / (2 * (Li j : ℝ))) *
          ‖hproblem.toIsBlockProximalGradientProblem.gradient_mapping (Li j) j
                (stage k j.1)‖ ^
            (2 : ℕ) : ℝ) : EReal) := by
  intro outer stage F
  let xj : effective_domain (separableSum g) :=
    ⟨stage k j.1, cbpg_auxiliary_iterate_mem_effective_domain hproblem x0 k j.1 (Nat.le_of_lt j.2)⟩
  have hsucc :
      stage k (j.1 + 1) =
        block_coordinate_update
          (stage k j.1)
          j
          (hproblem.toIsBlockProximalGradientProblem.prox_point (Li j) j (stage k j.1) -
            (stage k j.1) j) := by
    -- The next auxiliary stage is the canonical one-block prox update.
    simpa [block_coordinate_update] using
      cyclic_block_proximal_gradient_method_inner_succ hproblem
        (hproblem.interior_effective_domain_point x0) k j.2
  -- Apply the owner one-block sufficient-decrease theorem at the current auxiliary iterate.
  simpa [F, xj, hsucc] using
    hproblem.block_partial_gradient_sufficient_decrease j xj

/-- The objective decrease across one cyclic block update is bounded below by the
squared step norm scaled by `L_j / 2`:
`F(x^{k,j}) - F(x^{k,j+1}) ≥ (L_j / 2) ‖x^{k,j} - x^{k,j+1}‖^2`. -/
theorem cbpg_auxiliary_sufficient_decrease_step_norm
    (k : ℕ) (j : Fin p) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
    let F := f + separableSum g
    F (stage k j.1) - F (stage k (j.1 + 1)) ≥
      ((((Li j : ℝ) / 2) *
          ‖stage k j.1 - stage k (j.1 + 1)‖ ^
            (2 : ℕ) : ℝ) : EReal) := by
  intro outer stage F
  let xj : effective_domain (separableSum g) :=
    ⟨stage k j.1, cbpg_auxiliary_iterate_mem_effective_domain hproblem x0 k j.1 (Nat.le_of_lt j.2)⟩
  have hsucc :
      stage k (j.1 + 1) =
        block_coordinate_update
          (stage k j.1)
          j
          (hproblem.toIsBlockProximalGradientProblem.prox_point (Li j) j (stage k j.1) -
            (stage k j.1) j) := by
    simpa [block_coordinate_update] using
      cyclic_block_proximal_gradient_method_inner_succ hproblem
        (hproblem.interior_effective_domain_point x0) k j.2
  -- Apply the one-block decrease at the current stage and identify its successor.
  simpa [F, xj, hsucc] using
    hproblem.block_partial_gradient_sufficient_decrease_step_norm j xj

/-- Every outer CBPG objective value is finite, so it is neither `⊤` nor
`⊥`. -/
lemma cbpg_objective_value_finite
    (k : ℕ) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let F := f + separableSum g
    F (outer k) ≠ ⊤ ∧ F (outer k) ≠ ⊥ := by
  intro outer F
  have hxg : outer k ∈ effective_domain (separableSum g) := by
    simpa using cbpg_auxiliary_iterate_mem_effective_domain hproblem x0 k 0 (Nat.zero_le p)
  have hxf : outer k ∈ effective_domain f := by
    -- Effective-domain compatibility makes `f` finite at every CBPG outer iterate.
    exact interior_subset (hproblem.g_effective_domain_subset_interior_f_effective_domain hxg)
  have hf_top : f (outer k) ≠ ⊤ := (mem_effective_domain.mp hxf).ne
  have hg_top : separableSum g (outer k) ≠ ⊤ := (mem_effective_domain.mp hxg).ne
  have hf_bot : f (outer k) ≠ ⊥ := hproblem.f_ne_bot (outer k)
  have hg_bot : separableSum g (outer k) ≠ ⊥ := by
    -- Proper block penalties keep the separable regularizer away from `-∞`.
    rw [separableSum_apply]
    exact EReal.finset_sum_ne_bot Finset.univ
      (fun i ↦ g i ((outer k) i))
      (fun i _ ↦ (hproblem.block_g_proper i).ne_bot _)
  constructor
  · simpa [F, Pi.add_apply] using EReal.add_ne_top hf_top hg_top
  · simpa [F, Pi.add_apply] using EReal.add_ne_bot_iff.mpr ⟨hf_bot, hg_bot⟩

/-- The composite objective at each outer iterate is finite from above. -/
lemma cbpg_objective_value_ne_top (k : ℕ) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    (f + separableSum g) (outer k) ≠ ⊤ :=
  (cbpg_objective_value_finite hproblem x0 k).1

/-- The composite objective at each outer iterate is finite from below. -/
lemma cbpg_objective_value_ne_bot (k : ℕ) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    (f + separableSum g) (outer k) ≠ ⊥ :=
  (cbpg_objective_value_finite hproblem x0 k).2

/-- The first `n` auxiliary stage decreases telescope additively into the
full outer-cycle decrease. -/
lemma cbpg_outer_cycle_partial_additive_telescope
    (k n : ℕ) (hn : n ≤ p) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
    let F := f + separableSum g
    (Finset.sum (Finset.range n)
        (fun m ↦
          if hm : m < p then
            ((((Li ⟨m, hm⟩ : ℝ) / 2) *
                ‖stage k m - stage k (m + 1)‖ ^ (2 : ℕ) : ℝ) : EReal)
          else 0)) +
        F (stage k n) ≤
      F (outer k) := by
  intro outer stage F
  let δ : ℕ → EReal := fun m ↦
    if hm : m < p then
      ((((Li ⟨m, hm⟩ : ℝ) / 2) *
          ‖stage k m - stage k (m + 1)‖ ^ (2 : ℕ) : ℝ) : EReal)
    else 0
  -- Extend the additive bound by one stage at a time.
  induction n with
  | zero =>
      simp [stage, outer]
  | succ n ihn =>
      have hn_le : n ≤ p := Nat.le_of_succ_le hn
      have hn_lt : n < p := Nat.lt_of_succ_le hn
      have hprefix :
          Finset.sum (Finset.range n) δ + F (stage k n) ≤ F (outer k) := by
        exact ihn hn_le
      have hstage_sub :
          δ n ≤ F (stage k n) - F (stage k (n + 1)) := by
        -- Convert the stagewise sufficient decrease into the prefix summand shape `δ n`.
        simpa only [δ, dite_eq_left hn_lt] using
          (cbpg_auxiliary_sufficient_decrease_step_norm hproblem x0 k ⟨n, hn_lt⟩ :
            F (stage k n) - F (stage k (n + 1)) ≥
              ((((Li ⟨n, hn_lt⟩ : ℝ) / 2) *
                  ‖stage k n - stage k (n + 1)‖ ^ (2 : ℕ) : ℝ) : EReal))
      have hstage :
          δ n + F (stage k (n + 1)) ≤ F (stage k n) := by
        -- Rewrite the stage estimate in additive form before appending it to the prefix.
        exact EReal.add_le_of_le_sub hstage_sub
      calc
        (Finset.sum (Finset.range (n + 1)) δ) + F (stage k (n + 1)) =
            Finset.sum (Finset.range n) δ + (δ n + F (stage k (n + 1))) := by
          rw [Finset.sum_range_succ]
          abel
        _ ≤ Finset.sum (Finset.range n) δ + F (stage k n) := by
          calc
            Finset.sum (Finset.range n) δ + (δ n + F (stage k (n + 1))) =
                (δ n + F (stage k (n + 1))) + Finset.sum (Finset.range n) δ := by
              abel
            _ ≤ F (stage k n) + Finset.sum (Finset.range n) δ := by
              exact add_le_add_left hstage (Finset.sum (Finset.range n) δ)
            _ = Finset.sum (Finset.range n) δ + F (stage k n) := by
              abel
        _ ≤ F (outer k) := hprefix

/-- Summing the stagewise additive telescope across all `p` blocks gives
the full outer-cycle additive decrease inequality. -/
lemma cbpg_outer_cycle_additive_telescope
    (k : ℕ) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
    let F := f + separableSum g
    (Finset.sum Finset.univ
        (fun j : Fin p ↦
          ((((Li j : ℝ) / 2) *
              ‖stage k j.1 - stage k (j.1 + 1)‖ ^ (2 : ℕ) : ℝ) : EReal))) +
        F (outer (k + 1)) ≤
      F (outer k) := by
  intro outer stage F
  have hpartial :=
    cbpg_outer_cycle_partial_additive_telescope hproblem x0 k p (Nat.le_refl p)
  let φ : ℕ → EReal := fun m ↦
    if hm : m < p then
      ((((Li ⟨m, hm⟩ : ℝ) / 2) *
          ‖stage k m - stage k (m + 1)‖ ^ (2 : ℕ) : ℝ) : EReal)
    else 0
  have hsum :
      Finset.sum Finset.univ
          (fun j : Fin p ↦
            ((((Li j : ℝ) / 2) *
                ‖stage k j.1 - stage k (j.1 + 1)‖ ^ (2 : ℕ) : ℝ) : EReal)) =
        Finset.sum (Finset.range p)
          φ := by
    simpa [φ] using (Fin.sum_univ_eq_sum_range φ p)
  -- The terminal stage of the prefix is the next outer iterate.
  calc
    (Finset.sum Finset.univ
        (fun j : Fin p ↦
          ((((Li j : ℝ) / 2) *
              ‖stage k j.1 - stage k (j.1 + 1)‖ ^ (2 : ℕ) : ℝ) : EReal))) +
        F (outer (k + 1)) =
        (Finset.sum (Finset.range p) φ) +
          F (stage k p) := by
      rw [hsum]
      simp only [outer, stage, cyclic_block_proximal_gradient_method_succ]
    _ ≤ F (outer k) := hpartial

/-- Replacing each block coefficient `L_j / 2` by the smaller common
coefficient `L_min / 2` yields a lower bound for the full-cycle quadratic term. -/
lemma cbpg_outer_cycle_real_coefficient_bound
    [Nonempty (Fin p)]
    (k : ℕ) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
    let toPiLp := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm
    let Lmin := cbpg_min_block_stepsize Li
    ((Lmin : ℝ) / 2) * ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ^ (2 : ℕ) ≤
      Finset.sum Finset.univ
        (fun j : Fin p ↦
          ((Li j : ℝ) / 2) * ‖stage k j.1 - stage k (j.1 + 1)‖ ^ (2 : ℕ)) := by
  intro outer stage toPiLp Lmin
  -- First rewrite the outer-step norm square as the sum of the orthogonal stage norms.
  calc
    ((Lmin : ℝ) / 2) * ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ^ (2 : ℕ) =
        ((Lmin : ℝ) / 2) *
          Finset.sum Finset.univ
            (fun j : Fin p ↦ ‖stage k j.1 - stage k (j.1 + 1)‖ ^ (2 : ℕ)) := by
      rw [cbpg_outer_step_sq_norm_eq_sum_auxiliary_sq_norm]
    _ =
        Finset.sum Finset.univ
          (fun j : Fin p ↦
            ((Lmin : ℝ) / 2) * ‖stage k j.1 - stage k (j.1 + 1)‖ ^ (2 : ℕ)) := by
      rw [Finset.mul_sum]
    _ ≤
        Finset.sum Finset.univ
          (fun j : Fin p ↦
            ((Li j : ℝ) / 2) * ‖stage k j.1 - stage k (j.1 + 1)‖ ^ (2 : ℕ)) := by
      refine Finset.sum_le_sum ?_
      intro j hj
      have hLmin_le_pos : Lmin ≤ Li j := by
        change Finset.univ.inf' Finset.univ_nonempty Li ≤ Li j
        exact Finset.inf'_le Li (Finset.mem_univ j)
      have hLmin_le : (Lmin : ℝ) ≤ (Li j : ℝ) := by
        exact_mod_cast hLmin_le_pos
      have hcoeff : ((Lmin : ℝ) / 2) ≤ ((Li j : ℝ) / 2) := by
        exact div_le_div_of_nonneg_right hLmin_le (by norm_num)
      have hsq_nonneg : 0 ≤ ‖stage k j.1 - stage k (j.1 + 1)‖ ^ (2 : ℕ) := by
        positivity
      exact mul_le_mul_of_nonneg_right hcoeff hsq_nonneg

/-- The real coefficient comparison can be transported once into `EReal`
before composing it with the additive telescope. -/
lemma cbpg_outer_cycle_ereal_coefficient_bound
    [Nonempty (Fin p)]
    (k : ℕ) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
    let toPiLp := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm
    let Lmin := cbpg_min_block_stepsize Li
    ((((Lmin : ℝ) / 2) *
        ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
      Finset.sum Finset.univ
        (fun j : Fin p ↦
          ((((Li j : ℝ) / 2) *
              ‖stage k j.1 - stage k (j.1 + 1)‖ ^ (2 : ℕ) : ℝ) : EReal)) := by
  intro outer stage toPiLp Lmin
  -- Keep the real algebra separate and cast it only once into the `EReal` additive telescope.
  have hreal :=
    cbpg_outer_cycle_real_coefficient_bound hproblem x0 k
  have hsum :
      (((Finset.sum Finset.univ
            (fun j : Fin p ↦
              ((Li j : ℝ) / 2) * ‖stage k j.1 - stage k (j.1 + 1)‖ ^ (2 : ℕ)) : ℝ) : EReal)) =
        Finset.sum Finset.univ
          (fun j : Fin p ↦
            ((((Li j : ℝ) / 2) *
                ‖stage k j.1 - stage k (j.1 + 1)‖ ^ (2 : ℕ) : ℝ) : EReal)) := by
    exact EReal.coe_finsetSum Finset.univ
      (fun j : Fin p ↦
        ((Li j : ℝ) / 2) * ‖stage k j.1 - stage k (j.1 + 1)‖ ^ (2 : ℕ))
  have hcast :
      ((((Lmin : ℝ) / 2) *
          ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
        (((Finset.sum Finset.univ
              (fun j : Fin p ↦
                ((Li j : ℝ) / 2) * ‖stage k j.1 - stage k (j.1 + 1)‖ ^ (2 : ℕ)) : ℝ) : EReal)) := by
    exact_mod_cast hreal
  exact hcast.trans_eq hsum

/-- For a nonempty block family, the objective decrease across one full CBPG cycle is
bounded below by the squared displacement scaled by `L_min / 2`, measured on the Hilbert product
`PiLp (2 : ENNReal) Ei` identified with the raw block tuple by
`PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei`,
`F(x^k) - F(x^{k+1}) ≥ (L_min / 2) ‖x₂^k - x₂^(k+1)‖^2`. -/
theorem cbpg_sufficient_decrease_outer_step
    [Nonempty (Fin p)]
    (k : ℕ) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let toPiLp := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm
    let F := f + separableSum g
    let Lmin := cbpg_min_block_stepsize Li
    F (outer k) - F (outer (k + 1)) ≥
      ((((Lmin : ℝ) / 2) *
          ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  intro outer toPiLp F Lmin
  let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
  -- Combine the additive telescope and the coefficient comparison before subtracting.
  have hcoeff :
      ((((Lmin : ℝ) / 2) *
          ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
        Finset.sum Finset.univ
          (fun j : Fin p ↦
            ((((Li j : ℝ) / 2) *
                ‖stage k j.1 - stage k (j.1 + 1)‖ ^ (2 : ℕ) : ℝ) : EReal)) :=
    cbpg_outer_cycle_ereal_coefficient_bound hproblem x0 k
  have htelescope :
      (Finset.sum Finset.univ
          (fun j : Fin p ↦
            ((((Li j : ℝ) / 2) *
                ‖stage k j.1 - stage k (j.1 + 1)‖ ^ (2 : ℕ) : ℝ) : EReal))) +
          F (outer (k + 1)) ≤
        F (outer k) :=
    cbpg_outer_cycle_additive_telescope hproblem x0 k
  have hadd :
      ((((Lmin : ℝ) / 2) *
          ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ^ (2 : ℕ) : ℝ) : EReal) +
        F (outer (k + 1)) ≤
      F (outer k) := by
    calc
      ((((Lmin : ℝ) / 2) *
            ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ^ (2 : ℕ) : ℝ) : EReal) +
          F (outer (k + 1)) ≤
          (Finset.sum Finset.univ
              (fun j : Fin p ↦
                ((((Li j : ℝ) / 2) *
                    ‖stage k j.1 - stage k (j.1 + 1)‖ ^ (2 : ℕ) : ℝ) : EReal))) +
            F (outer (k + 1)) := by
        simpa [add_assoc, add_left_comm, add_comm] using
          add_le_add_left hcoeff (F (outer (k + 1)))
      _ ≤ F (outer k) := htelescope
  have hfinite : F (outer (k + 1)) ≠ ⊤ ∧ F (outer (k + 1)) ≠ ⊥ :=
    cbpg_objective_value_finite hproblem x0 (k + 1)
  -- Convert the additive estimate back to the stated subtraction form only at the end.
  have hsub :
      ((((Lmin : ℝ) / 2) *
          ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
        F (outer k) - F (outer (k + 1)) := by
    exact (EReal.le_sub_iff_add_le (.inl hfinite.2) (.inl hfinite.1)).2 hadd
  simpa using hsub

/-- A cyclic sweep over an empty block family leaves the outer iterate unchanged. -/
private theorem cbpg_outer_step_eq_of_no_blocks
    (hp : p = 0) (k : ℕ) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    outer (k + 1) = outer k := by
  dsimp only
  rw [cyclic_block_proximal_gradient_method_succ]
  simp [hp]

/-- For a nonempty block family, the squared displacement in the Hilbert product scaled by
half the minimum block parameter is nonnegative in `EReal`. -/
private theorem cbpg_outer_step_descent_term_nonneg
    [Nonempty (Fin p)] (k : ℕ) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let toPiLp := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm
    let Lmin := cbpg_min_block_stepsize Li
    (0 : EReal) ≤
      ((((Lmin : ℝ) / 2) *
          ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  intro outer toPiLp Lmin
  have hreal_nonneg :
      0 ≤ ((Lmin : ℝ) / 2) * ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ^ (2 : ℕ) := by
    refine mul_nonneg ?_ (sq_nonneg _)
    exact div_nonneg (le_of_lt (PosReal.coe_pos Lmin)) (by positivity)
  exact_mod_cast hreal_nonneg

/-- Starting in the effective domain of the block-separable regularizer, each full cyclic
block proximal-gradient sweep weakly decreases the composite objective. -/
theorem cbpg_objective_step_monotone
    (k : ℕ) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let F := f + separableSum g
    F (outer (k + 1)) ≤ F (outer k) := by
  cases p with
  | zero =>
      intro outer F
      have hxsucc : outer (k + 1) = outer k :=
        cbpg_outer_step_eq_of_no_blocks hproblem x0 rfl k
      rw [hxsucc]
  | succ p =>
      intro outer F
      let toPiLp := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm
      let Lmin := cbpg_min_block_stepsize Li
      let Δ : EReal :=
        ((((Lmin : ℝ) / 2) *
            ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ^ (2 : ℕ) : ℝ) : EReal)
      have hΔ_nonneg : 0 ≤ Δ := cbpg_outer_step_descent_term_nonneg hproblem x0 k
      have hstep : F (outer (k + 1)) + Δ ≤ F (outer k) := by
        simpa only [add_comm] using
          (EReal.add_le_of_le_sub (cbpg_sufficient_decrease_outer_step hproblem x0 k) :
            Δ + F (outer (k + 1)) ≤ F (outer k))
      exact (le_add_of_nonneg_right hΔ_nonneg).trans hstep

/-- Along the outer iterates from a feasible starting point, the composite objective
values form an antitone sequence. -/
theorem cbpg_objective_values_antitone :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    Antitone (fun k ↦ (f + separableSum g) (outer k)) :=
  antitone_nat_of_succ_le (cbpg_objective_step_monotone hproblem x0)

/-- Starting in the effective domain of the block-separable regularizer, consecutive outer
iterates of the cyclic block proximal-gradient method have equal composite objective values
if and only if the iterates agree. -/
theorem cbpg_objective_step_eq_iff_eq
    (k : ℕ) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let F := f + separableSum g
    F (outer (k + 1)) = F (outer k) ↔ outer k = outer (k + 1) := by
  cases p with
  | zero =>
      intro outer F
      have hxsucc : outer (k + 1) = outer k :=
        cbpg_outer_step_eq_of_no_blocks hproblem x0 rfl k
      simp [hxsucc]
  | succ p =>
      intro outer F
      constructor
      · intro hF
        let toPiLp := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm
        let Lmin := cbpg_min_block_stepsize Li
        let Δ : EReal :=
          ((((Lmin : ℝ) / 2) *
              ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ^ (2 : ℕ) : ℝ) : EReal)
        have hsub_nonpos : F (outer k) - F (outer (k + 1)) ≤ 0 := by
          simpa [hF] using
            (EReal.sub_self_le_zero : F (outer k) - F (outer k) ≤ 0)
        have hΔ_nonpos : Δ ≤ 0 :=
          (cbpg_sufficient_decrease_outer_step hproblem x0 k).trans hsub_nonpos
        have hΔ_eq_zero : Δ = 0 :=
          le_antisymm hΔ_nonpos (cbpg_outer_step_descent_term_nonneg hproblem x0 k)
        have hreal_eq_zero :
            ((Lmin : ℝ) / 2) * ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ^ (2 : ℕ) = 0 := by
          change (((((Lmin : ℝ) / 2) *
            ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ^ (2 : ℕ) : ℝ) : EReal)) = 0 at hΔ_eq_zero
          exact_mod_cast hΔ_eq_zero
        have hcoef_pos : 0 < (Lmin : ℝ) / 2 :=
          div_pos (PosReal.coe_pos Lmin) (by positivity)
        have hpow_eq_zero : ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ^ (2 : ℕ) = 0 :=
          (mul_eq_zero.mp hreal_eq_zero).resolve_left (ne_of_gt hcoef_pos)
        have hnorm_eq_zero : ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ = 0 :=
          eq_zero_of_pow_eq_zero hpow_eq_zero
        have hxPiLp : toPiLp (outer k) = toPiLp (outer (k + 1)) :=
          sub_eq_zero.mp (norm_eq_zero.mp hnorm_eq_zero)
        exact (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm.injective hxPiLp
      · intro hx
        simp [hx]

end

section

variable {p : ℕ} {Ei : Fin p → Type v}
variable [Nonempty (Fin p)]
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]
variable [∀ i, ProperSpace (Ei i)]

variable {f : ((i : Fin p) → Ei i) → EReal} {g : (i : Fin p) → Ei i → EReal}
variable {block_gradient : (i : Fin p) → ((j : Fin p) → Ei j) → Ei i}
variable {XStar : Set ((i : Fin p) → Ei i)} {FOpt : ℝ}
variable {Lf : NNReal} {Li : (i : Fin p) → PosReal}

variable (hproblem : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
variable (x0 : effective_domain (separableSum g))

omit [Nonempty (Fin p)] in
/-- Before the cyclic method reaches block `j`, the `j`-th coordinate of
the auxiliary iterate still agrees with the outer iterate. -/
lemma cbpg_auxiliary_iterate_apply_eq_outer_iterate
    (k m : ℕ) (j : Fin p) (hj : m ≤ j.1) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
    stage k m j = outer k j := by
  intro outer stage
  induction m with
  | zero =>
      -- The initial auxiliary stage is the current outer iterate itself.
      simp [stage]
  | succ m ihm =>
      have hm_lt_j : m < j.1 := Nat.lt_of_succ_le hj
      have hm_lt_p : m < p := lt_of_lt_of_le hm_lt_j (Nat.le_of_lt j.2)
      have hsucc :
          (stage k (m + 1)) =
            block_coordinate_update
              (stage k m)
              ⟨m, hm_lt_p⟩
              (hproblem.toIsBlockProximalGradientProblem.prox_point
                (Li ⟨m, hm_lt_p⟩)
                ⟨m, hm_lt_p⟩
                (stage k m) -
                (stage k m) ⟨m, hm_lt_p⟩) := by
        -- The successor auxiliary stage updates only the active block `⟨m, hm_lt_p⟩`.
        simpa [block_coordinate_update] using
          cyclic_block_proximal_gradient_method_inner_succ hproblem
            (hproblem.interior_effective_domain_point x0) k hm_lt_p
      have hne : (⟨m, hm_lt_p⟩ : Fin p) ≠ j := by
        intro hEq
        exact (Nat.ne_of_lt hm_lt_j) (congrArg Fin.val hEq)
      -- Since the updated block is still strictly before `j`, coordinate `j` is unchanged.
      rw [hsucc]
      simpa only [block_coordinate_update_apply_ne _ _ hne.symm] using ihm (Nat.le_of_lt hm_lt_j)

omit [Nonempty (Fin p)] in
/-- Once the cyclic method has updated block `j`, every later auxiliary
stage keeps the `j`-th coordinate equal to the outer successor. -/
lemma cbpg_auxiliary_iterate_apply_eq_outer_successor_of_lt
    (k m : ℕ) (j : Fin p) (hj : j.1 < m) (hm : m ≤ p) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
    stage k m j = outer (k + 1) j := by
  intro outer stage
  have hsuffix :
      ∀ r : ℕ, j.1 + 1 + r ≤ p →
        stage k (j.1 + 1 + r) j = stage k (j.1 + 1) j := by
    intro r hr
    induction r with
    | zero =>
        -- The suffix of length zero is exactly the stage right after block `j` is updated.
        simp
    | succ r ihr =>
        have hstage_lt : j.1 + 1 + r < p := Nat.lt_of_succ_le hr
        let jr : Fin p := ⟨j.1 + 1 + r, hstage_lt⟩
        have hsucc :
            (stage k (j.1 + 1 + r + 1)) =
              block_coordinate_update
                (stage k (j.1 + 1 + r))
                jr
                (hproblem.toIsBlockProximalGradientProblem.prox_point
                    (Li jr) jr (stage k (j.1 + 1 + r)) -
                  stage k (j.1 + 1 + r) jr) := by
          -- Every later auxiliary step updates only its active block `jr`.
          simpa [jr, block_coordinate_update] using
            cyclic_block_proximal_gradient_method_inner_succ hproblem
              (hproblem.interior_effective_domain_point x0) k hstage_lt
        have hne : j ≠ jr := by
          intro hEq
          have hval : j.1 = j.1 + 1 + r := by
            simpa [jr] using congrArg Fin.val hEq
          have hlt : j.1 < j.1 + 1 + r := by
            exact lt_of_lt_of_le (Nat.lt_succ_self j.1) (Nat.le_add_right _ _)
          exact (Nat.ne_of_lt hlt) hval
        -- After block `j` is updated, later block updates are all at indices
        -- strictly larger than `j`, so coordinate `j` stays fixed along the suffix.
        calc
          stage k (j.1 + 1 + (r + 1)) j =
              block_coordinate_update
                (stage k (j.1 + 1 + r))
                jr
                (hproblem.toIsBlockProximalGradientProblem.prox_point
                    (Li jr) jr (stage k (j.1 + 1 + r)) -
                  stage k (j.1 + 1 + r) jr) j := by
            simpa [Nat.add_assoc] using congrArg (fun z : (i : Fin p) → Ei i ↦ z j) hsucc
          _ = stage k (j.1 + 1 + r) j := by
            simp [block_coordinate_update_apply_ne, hne]
          _ = stage k (j.1 + 1) j := by
            exact ihr (Nat.le_of_succ_le hr)
  have hj_succ : j.1 + 1 ≤ m := Nat.succ_le_of_lt hj
  let r : ℕ := m - (j.1 + 1)
  have hr : j.1 + 1 + r = m := by
    dsimp [r]
    exact Nat.add_sub_of_le hj_succ
  have hstable :
      stage k p j = stage k (j.1 + 1) j := by
    let rp : ℕ := p - (j.1 + 1)
    have hrp : j.1 + 1 + rp = p := by
      dsimp [rp]
      exact Nat.add_sub_of_le (Nat.succ_le_of_lt j.2)
    have hsuffix_rp : stage k (j.1 + 1 + rp) j = stage k (j.1 + 1) j := by
      exact hsuffix rp (by simp [hrp])
    simpa [rp, hrp] using hsuffix_rp
  calc
    stage k m j = stage k (j.1 + 1) j := by
      simpa [r, hr] using hsuffix r (by simpa [hr] using hm)
    _ = stage k p j := by
      exact hstable.symm
    _ = outer (k + 1) j := by
      simp only [outer, stage, cyclic_block_proximal_gradient_method_succ]

omit [Nonempty (Fin p)] in
/-- After block `j` is updated, its value at any later stage of the same cycle agrees
with its value immediately after the update. -/
lemma cbpg_stage_updated_coordinate_eq_later_stage
    (k : ℕ) (j : Fin p) {m : ℕ} (hj : j.1 + 1 ≤ m) (hm : m ≤ p) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
    stage k m j = stage k (j.1 + 1) j :=
  (cbpg_auxiliary_iterate_apply_eq_outer_successor_of_lt hproblem x0 k m j hj hm).trans
    (cbpg_auxiliary_iterate_apply_eq_outer_successor_of_lt hproblem x0 k (j.1 + 1) j
      (Nat.lt_succ_self _) j.2).symm

omit [Nonempty (Fin p)] in
/-- The supremum norm of the displacement from the stage before block `j` is updated
to the end of that cycle is bounded by the supremum norm of the full outer step. -/
lemma cbpg_suffix_displacement_norm_le_outer_step_norm (k : ℕ) (j : Fin p) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
    ‖stage k j.1 - outer (k + 1)‖ ≤ ‖outer k - outer (k + 1)‖ := by
  intro outer stage
  suffices h : ‖stage k j.1 - outer (k + 1)‖₊ ≤ ‖outer k - outer (k + 1)‖₊ by
    exact_mod_cast h
  rw [Pi.nnnorm_def, Pi.nnnorm_def]
  refine Finset.sup_le fun i _ ↦ ?_
  by_cases hij : i.1 < j.1
  · have hcoord : stage k j.1 i = outer (k + 1) i :=
      cbpg_auxiliary_iterate_apply_eq_outer_successor_of_lt hproblem x0 k j.1 i hij j.2.le
    simp [hcoord]
  · have hcoord : stage k j.1 i = outer k i :=
      cbpg_auxiliary_iterate_apply_eq_outer_iterate hproblem x0 k j.1 i (le_of_not_gt hij)
    simpa only [Pi.sub_apply, hcoord] using
      (Finset.le_sup (s := (Finset.univ : Finset (Fin p)))
        (f := fun i ↦ ‖(outer k - outer (k + 1)) i‖₊) (Finset.mem_univ i))

omit [Nonempty (Fin p)] in
/-- In the Euclidean product norm, the displacement from the stage before block `j`
is updated to the end of that cycle is bounded by the full outer-step displacement. -/
lemma cbpg_suffix_displacement_toPiLp_norm_le_outer_step (k : ℕ) (j : Fin p) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
    let toPiLp := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm
    ‖toPiLp (stage k j.1) - toPiLp (outer (k + 1))‖ ≤
      ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ := by
  intro outer stage toPiLp
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hij : i.1 < j.1
  · have hcoord : stage k j.1 i = outer (k + 1) i :=
      cbpg_auxiliary_iterate_apply_eq_outer_successor_of_lt hproblem x0 k j.1 i hij j.2.le
    simp [toPiLp, hcoord]
  · have hcoord : stage k j.1 i = outer k i :=
      cbpg_auxiliary_iterate_apply_eq_outer_iterate hproblem x0 k j.1 i (le_of_not_gt hij)
    simp [toPiLp, hcoord]

omit [Nonempty (Fin p)] in
/-- The prefix displacement accumulated before stage `m` is coordinatewise
a truncation of the full outer-step displacement, so its transported `PiLp` norm is no larger. -/
lemma CBPG.prefix_norm_le_outer_step
    (k m : ℕ) (hm : m ≤ p) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
    let toPiLp := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm
    ‖toPiLp (outer k) - toPiLp (stage k m)‖ ≤ ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ := by
  intro outer stage toPiLp
  have hsq :
      ‖toPiLp (outer k) - toPiLp (stage k m)‖ ^ (2 : ℕ) ≤
        ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ^ (2 : ℕ) := by
    -- Rewrite both squared `PiLp` norms as sums of squared block-coordinate norms.
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum ?_
    intro i hi
    by_cases him : m ≤ i.1
    · have hcoord :
          stage k m i = outer k i :=
        cbpg_auxiliary_iterate_apply_eq_outer_iterate hproblem x0 k m i him
      -- If block `i` has not been visited yet, the prefix displacement vanishes in that coordinate.
      simp [toPiLp, hcoord]
    · have him_lt : i.1 < m := Nat.lt_of_not_ge him
      have hcoord :
          stage k m i = outer (k + 1) i :=
        cbpg_auxiliary_iterate_apply_eq_outer_successor_of_lt hproblem x0 k m i him_lt hm
      -- If block `i` has already been visited, the prefix displacement matches the full outer step.
      simp [toPiLp, hcoord]
  -- Nonnegativity of norms lets us pass from the squared inequality back to the norm inequality.
  nlinarith [hsq, norm_nonneg (toPiLp (outer k) - toPiLp (stage k m)),
    norm_nonneg (toPiLp (outer k) - toPiLp (outer (k + 1)))]

omit [Nonempty (Fin p)] in
/-- The outer-step objective gap is represented by a real difference,
because both endpoint objective values are finite. -/
lemma cbpg_objective_gap_eq_coe_toReal_sub
    (k : ℕ) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let F := f + separableSum g
    F (outer k) - F (outer (k + 1)) =
      ((((F (outer k)).toReal - (F (outer (k + 1))).toReal : ℝ)) : EReal) := by
  intro outer F
  have hk_val : F (outer k) = ((((F (outer k)).toReal : ℝ)) : EReal) := by
    -- The current outer objective value is finite, so it is exactly its `toReal` coercion.
    exact
      (EReal.coe_toReal
        (cbpg_objective_value_finite hproblem x0 k).1
        (cbpg_objective_value_finite hproblem x0 k).2).symm
  have hk1_val : F (outer (k + 1)) = ((((F (outer (k + 1))).toReal : ℝ)) : EReal) := by
    -- The next outer objective value is finite for the same reason.
    exact
      (EReal.coe_toReal
        (cbpg_objective_value_finite hproblem x0 (k + 1)).1
        (cbpg_objective_value_finite hproblem x0 (k + 1)).2).symm
  -- Once both endpoints are rewritten as real coercions, the objective gap is a real subtraction.
  rw [hk_val, hk1_val, EReal.coe_sub]
  simp

omit [Nonempty (Fin p)] in
/-- At stage `j`, the cyclic residual term
`(1 / (2 L_j)) ‖G^j_{L_j}(x^{k,j})‖²` is exactly the corresponding step-norm term
`(L_j / 2) ‖x^{k,j} - x^{k,j+1}‖²`. -/
private lemma CBPG.stage_residual_term_eq_step_term
    (k : ℕ) (j : Fin p) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let hcore := hproblem.toIsBlockProximalGradientProblem
    let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
    ((1 : ℝ) / (2 * (Li j : ℝ))) * ‖hcore.gradient_mapping (Li j) j (stage k j.1)‖ ^ (2 : ℕ) =
      ((Li j : ℝ) / 2) * ‖(stage k j.1) - (stage k (j.1 + 1))‖ ^ (2 : ℕ) := by
  intro outer hcore stage
  have hsucc :
      (stage k (j.1 + 1)) =
        block_coordinate_update
          (stage k j.1)
          j
          (hproblem.toIsBlockProximalGradientProblem.prox_point (Li j) j (stage k j.1) -
            stage k j.1 j) := by
    -- The successor auxiliary iterate is the canonical one-block prox update at stage `j`.
    simpa [block_coordinate_update] using
      cyclic_block_proximal_gradient_method_inner_succ hproblem
        (hproblem.interior_effective_domain_point x0) k j.2
  have hprox :
      hproblem.toIsBlockProximalGradientProblem.prox_point (Li j) j (stage k j.1) =
        stage k (j.1 + 1) j := by
    -- Reading the active coordinate of the stage update recovers the prox point itself.
    simpa [block_coordinate_update] using
      congrArg (fun z : (i : Fin p) → Ei i ↦ z j) hsucc.symm
  have hstage_map :
      hcore.gradient_mapping (Li j) j (stage k j.1) =
        (Li j : ℝ) • (stage k j.1 j - stage k (j.1 + 1) j) := by
    -- The stage residual is exactly the stepsize times the active block displacement.
    calc
      hcore.gradient_mapping (Li j) j (stage k j.1) =
          (Li j : ℝ) •
            (stage k j.1 j -
              hproblem.toIsBlockProximalGradientProblem.prox_point (Li j) j (stage k j.1)) := by
        rw [hproblem.toIsBlockProximalGradientProblem.gradient_mapping_def
          (Li j) (stage k j.1) j]
      _ = (Li j : ℝ) • (stage k j.1 j - stage k (j.1 + 1) j) := by
        rw [hprox]
  have hLi_pos : 0 < (Li j : ℝ) := (Li j).2
  have hLi_ne : (Li j : ℝ) ≠ 0 := hLi_pos.ne'
  -- Replace the gradient-mapping norm by the active block step norm and simplify the scalar.
  rw [hstage_map, norm_smul, Real.norm_of_nonneg (le_of_lt hLi_pos),
    cbpg_auxiliary_step_norm_eq_block_norm hproblem x0 k j]
  field_simp [hLi_ne]
  rfl

/-- Rewriting the outer-step objective gap as a real scalar `Δk`
packages both the full-cycle step bound and the active-stage residual bound into ordinary real
inequalities. -/
lemma cbpg_objective_gap_real_bounds
    (k : ℕ) (j : Fin p) :
    let hcore := hproblem.toIsBlockProximalGradientProblem
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
    let toPiLp := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm
    let F := f + separableSum g
    let Lmin := cbpg_min_block_stepsize Li
    let Δk : ℝ := (F (outer k)).toReal - (F (outer (k + 1))).toReal
    0 ≤ Δk ∧
      ((Lmin : ℝ) / 2) * ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ^ (2 : ℕ) ≤ Δk ∧
      ((1 : ℝ) / (2 * (Li j : ℝ))) * ‖hcore.gradient_mapping (Li j) j (stage k j.1)‖ ^ (2 : ℕ) ≤ Δk := by
  intro hcore outer stage toPiLp F Lmin
  dsimp
  have houterE :
      F (outer k) - F (outer (k + 1)) ≥
        ((((Lmin : ℝ) / 2) * ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ^ (2 : ℕ) : ℝ) :
          EReal) :=
    cbpg_sufficient_decrease_outer_step hproblem x0 k
  have hgap :
      F (outer k) - F (outer (k + 1)) =
        (((F (outer k)).toReal - (F (outer (k + 1))).toReal : ℝ) : EReal) :=
    cbpg_objective_gap_eq_coe_toReal_sub hproblem x0 k
  have houterR :
      ((Lmin : ℝ) / 2) * ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ^ (2 : ℕ) ≤
        (F (outer k)).toReal - (F (outer (k + 1))).toReal := by
    -- Rewrite the outer-step decrease bound through the real gap `Δk`.
    rw [hgap] at houterE
    exact_mod_cast houterE
  have houterCoeff_nonneg :
      0 ≤ ((Lmin : ℝ) / 2) * ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ^ (2 : ℕ) := by
    -- The full-cycle decrease term is a positive coefficient times a squared norm.
    refine mul_nonneg ?_ (sq_nonneg _)
    exact div_nonneg (le_of_lt (PosReal.coe_pos Lmin)) (by positivity)
  have hgap_nonneg :
      0 ≤ (F (outer k)).toReal - (F (outer (k + 1))).toReal :=
    le_trans houterCoeff_nonneg houterR
  have hsummand_nonneg :
      ∀ i : Fin p,
        0 ≤ ((((Li i : ℝ) / 2) * ‖(stage k i.1) - (stage k (i.1 + 1))‖ ^ (2 : ℕ) : ℝ) : EReal) := by
    intro i
    exact_mod_cast (show 0 ≤ ((Li i : ℝ) / 2) * ‖(stage k i.1) - (stage k (i.1 + 1))‖ ^ (2 : ℕ) by
      refine mul_nonneg ?_ (sq_nonneg _)
      exact div_nonneg (le_of_lt (Li i).2) (by positivity))
  have hsumE :
      Finset.sum Finset.univ
          (fun i : Fin p ↦
            ((((Li i : ℝ) / 2) * ‖(stage k i.1) - (stage k (i.1 + 1))‖ ^ (2 : ℕ) : ℝ) : EReal)) ≤
        F (outer k) - F (outer (k + 1)) := by
    have hfinite : F (outer (k + 1)) ≠ ⊤ ∧ F (outer (k + 1)) ≠ ⊥ :=
      cbpg_objective_value_finite hproblem x0 (k + 1)
    -- The additive telescope packages the whole cycle decrease as a sum of nonnegative block
    -- contributions.
    exact
      (EReal.le_sub_iff_add_le (.inl hfinite.2) (.inl hfinite.1)).2
        (cbpg_outer_cycle_additive_telescope hproblem x0 k)
  let stageTerm : EReal :=
    ((((Li j : ℝ) / 2) * ‖(stage k j.1) - (stage k (j.1 + 1))‖ ^ (2 : ℕ) : ℝ) : EReal)
  have hstageTerm_le :
      stageTerm ≤ F (outer k) - F (outer (k + 1)) := by
    have hterm_le_sum :
        stageTerm ≤
          Finset.sum Finset.univ
            (fun i : Fin p ↦
              ((((Li i : ℝ) / 2) * ‖(stage k i.1) - (stage k (i.1 + 1))‖ ^ (2 : ℕ) : ℝ) : EReal)) := by
      -- A single nonnegative stage contribution is bounded by the sum over the whole cycle.
      simpa [stageTerm] using
        (Finset.single_le_sum
          (fun i _ ↦ hsummand_nonneg i)
          (Finset.mem_univ j))
    exact hterm_le_sum.trans hsumE
  have hresidualE :
      ((((1 : ℝ) / (2 * (Li j : ℝ))) * ‖hcore.gradient_mapping (Li j) j (stage k j.1)‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
        F (outer k) - F (outer (k + 1)) := by
    have hterm_eq :
        ((((1 : ℝ) / (2 * (Li j : ℝ))) * ‖hcore.gradient_mapping (Li j) j (stage k j.1)‖ ^ (2 : ℕ) : ℝ) : EReal) =
          stageTerm := by
      -- Replace the stage residual term by the equivalent stage step-norm term.
      exact congrArg (fun r : ℝ ↦ ((r : ℝ) : EReal))
        (CBPG.stage_residual_term_eq_step_term hproblem x0 k j)
    rw [hterm_eq]
    exact hstageTerm_le
  have hresidualR :
      ((1 : ℝ) / (2 * (Li j : ℝ))) * ‖hcore.gradient_mapping (Li j) j (stage k j.1)‖ ^ (2 : ℕ) ≤
        (F (outer k)).toReal - (F (outer (k + 1))).toReal := by
    -- Rewrite the residual estimate through the same real gap `Δk`.
    rw [cbpg_objective_gap_eq_coe_toReal_sub hproblem x0 k] at hresidualE
    exact_mod_cast hresidualE
  exact ⟨hgap_nonneg, houterR, hresidualR⟩

/-- The full outer-step displacement is bounded by the square root of the
real objective gap `Δk`. -/
private lemma CBPG.outer_step_le_sqrt_gap
    (k : ℕ) :
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let toPiLp := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm
    let F := f + separableSum g
    let Lmin := cbpg_min_block_stepsize Li
    let Δk : ℝ := (F (outer k)).toReal - (F (outer (k + 1))).toReal
    ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ≤
      (Real.sqrt 2 / Real.sqrt (Lmin : ℝ)) * Real.sqrt Δk := by
  intro outer toPiLp F Lmin
  dsimp
  classical
  let j0 : Fin p := Classical.choice ‹Nonempty (Fin p)›
  obtain ⟨hΔ_nonneg, houterR, _⟩ :=
    cbpg_objective_gap_real_bounds hproblem x0 k j0
  have hLmin_pos : 0 < (Lmin : ℝ) := PosReal.coe_pos Lmin
  have hright_nonneg :
      0 ≤
        (Real.sqrt 2 / Real.sqrt (Lmin : ℝ)) *
          Real.sqrt ((F (outer k)).toReal - (F (outer (k + 1))).toReal) := by
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  -- Square both sides and use the outer-step quadratic decrease bound for the full cycle.
  have hsquare :
      ((Real.sqrt 2 / Real.sqrt (Lmin : ℝ)) *
          Real.sqrt ((F (outer k)).toReal - (F (outer (k + 1))).toReal)) ^ (2 : ℕ) =
        (2 / (Lmin : ℝ)) * ((F (outer k)).toReal - (F (outer (k + 1))).toReal) := by
    calc
      ((Real.sqrt 2 / Real.sqrt (Lmin : ℝ)) *
          Real.sqrt ((F (outer k)).toReal - (F (outer (k + 1))).toReal)) ^ (2 : ℕ) =
          (Real.sqrt ((2 : ℝ) / (Lmin : ℝ)) *
            Real.sqrt ((F (outer k)).toReal - (F (outer (k + 1))).toReal)) ^ (2 : ℕ) := by
        rw [Real.sqrt_div (show 0 ≤ (2 : ℝ) by norm_num)]
      _ = (Real.sqrt (((2 : ℝ) / (Lmin : ℝ)) *
            ((F (outer k)).toReal - (F (outer (k + 1))).toReal))) ^ (2 : ℕ) := by
        rw [← Real.sqrt_mul (show 0 ≤ (2 : ℝ) / (Lmin : ℝ) by positivity)]
      _ = (2 / (Lmin : ℝ)) * ((F (outer k)).toReal - (F (outer (k + 1))).toReal) := by
        simpa [pow_two] using
          (Real.sq_sqrt (show 0 ≤
            ((2 : ℝ) / (Lmin : ℝ)) * ((F (outer k)).toReal - (F (outer (k + 1))).toReal) by
              exact mul_nonneg (by positivity) hΔ_nonneg))
  have hsq :
      ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ^ (2 : ℕ) ≤
        ((Real.sqrt 2 / Real.sqrt (Lmin : ℝ)) *
          Real.sqrt ((F (outer k)).toReal - (F (outer (k + 1))).toReal)) ^ (2 : ℕ) := by
    rw [hsquare]
    have hc_pos : 0 < ((Lmin : ℝ) / 2) := by positivity
    have houterR' :
        ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ^ (2 : ℕ) * ((Lmin : ℝ) / 2) ≤
          (F (outer k)).toReal - (F (outer (k + 1))).toReal := by
      simpa [outer, toPiLp, F, Lmin, mul_comm, mul_left_comm, mul_assoc] using houterR
    have hdiv :
        ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ^ (2 : ℕ) ≤
          ((F (outer k)).toReal - (F (outer (k + 1))).toReal) / ((Lmin : ℝ) / 2) := by
      exact (le_div_iff₀ hc_pos).2 houterR'
    have hdiv_eq :
        ((F (outer k)).toReal - (F (outer (k + 1))).toReal) / ((Lmin : ℝ) / 2) =
          (2 / (Lmin : ℝ)) * ((F (outer k)).toReal - (F (outer (k + 1))).toReal) := by
      field_simp [ne_of_gt hLmin_pos]
    rw [hdiv_eq] at hdiv
    exact hdiv
  exact (sq_le_sq₀ (norm_nonneg _) hright_nonneg).mp hsq

/-- The active stage residual is bounded by the square root of the same
real objective gap `Δk`. -/
private lemma CBPG.stage_residual_le_sqrt_gap
    (k : ℕ) (j : Fin p) :
    let hcore := hproblem.toIsBlockProximalGradientProblem
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
    let F := f + separableSum g
    let Δk : ℝ := (F (outer k)).toReal - (F (outer (k + 1))).toReal
    ‖hcore.gradient_mapping (Li j) j (stage k j.1)‖ ≤
      Real.sqrt (2 * (Li j : ℝ)) * Real.sqrt Δk := by
  intro hcore outer stage F
  dsimp
  obtain ⟨hΔ_nonneg, _, hstageR⟩ :=
    cbpg_objective_gap_real_bounds hproblem x0 k j
  have hright_nonneg :
      0 ≤
        Real.sqrt (2 * (Li j : ℝ)) *
          Real.sqrt ((F (outer k)).toReal - (F (outer (k + 1))).toReal) := by
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  -- Square both sides and use the stagewise decrease estimate for the active block.
  have hsquare :
      (Real.sqrt (2 * (Li j : ℝ)) *
          Real.sqrt ((F (outer k)).toReal - (F (outer (k + 1))).toReal)) ^ (2 : ℕ) =
        (2 * (Li j : ℝ)) * ((F (outer k)).toReal - (F (outer (k + 1))).toReal) := by
    calc
      (Real.sqrt (2 * (Li j : ℝ)) *
          Real.sqrt ((F (outer k)).toReal - (F (outer (k + 1))).toReal)) ^ (2 : ℕ) =
          (Real.sqrt ((2 * (Li j : ℝ)) *
            ((F (outer k)).toReal - (F (outer (k + 1))).toReal))) ^ (2 : ℕ) := by
        have hLi_nonneg : 0 ≤ (Li j : ℝ) := le_of_lt (Li j).2
        rw [← Real.sqrt_mul (show 0 ≤ 2 * (Li j : ℝ) by nlinarith)]
      _ = (2 * (Li j : ℝ)) * ((F (outer k)).toReal - (F (outer (k + 1))).toReal) := by
        have hprod_nonneg :
            0 ≤ (2 * (Li j : ℝ)) * ((F (outer k)).toReal - (F (outer (k + 1))).toReal) := by
          have htwoLi_nonneg : 0 ≤ 2 * (Li j : ℝ) := by
            have hLi_nonneg : 0 ≤ (Li j : ℝ) := le_of_lt (Li j).2
            nlinarith
          exact mul_nonneg htwoLi_nonneg hΔ_nonneg
        simpa [pow_two] using Real.sq_sqrt hprod_nonneg
  have hsq :
      ‖hcore.gradient_mapping (Li j) j (stage k j.1)‖ ^ (2 : ℕ) ≤
        (Real.sqrt (2 * (Li j : ℝ)) *
          Real.sqrt ((F (outer k)).toReal - (F (outer (k + 1))).toReal)) ^ (2 : ℕ) := by
    rw [hsquare]
    have hc_pos : 0 < 1 / (2 * (Li j : ℝ)) := by
      have hLi_pos : 0 < (Li j : ℝ) := (Li j).2
      positivity
    have hstageR' :
        ‖hcore.gradient_mapping (Li j) j (stage k j.1)‖ ^ (2 : ℕ) * (1 / (2 * (Li j : ℝ))) ≤
          (F (outer k)).toReal - (F (outer (k + 1))).toReal := by
      simpa [hcore, outer, stage, F, mul_comm, mul_left_comm, mul_assoc] using hstageR
    have hdiv :
        ‖hcore.gradient_mapping (Li j) j (stage k j.1)‖ ^ (2 : ℕ) ≤
          ((F (outer k)).toReal - (F (outer (k + 1))).toReal) / (1 / (2 * (Li j : ℝ))) := by
      exact (le_div_iff₀ hc_pos).2 hstageR'
    have hdiv_eq :
        ((F (outer k)).toReal - (F (outer (k + 1))).toReal) / (1 / (2 * (Li j : ℝ))) =
          (2 * (Li j : ℝ)) * ((F (outer k)).toReal - (F (outer (k + 1))).toReal) := by
      field_simp [show (2 * (Li j : ℝ)) ≠ 0 by
        have hLi_pos : 0 < (Li j : ℝ) := (Li j).2
        nlinarith]
    rw [hdiv_eq] at hdiv
    simpa [mul_assoc, mul_left_comm, mul_comm] using hdiv
  exact (sq_le_sq₀ (norm_nonneg _) hright_nonneg).mp hsq

/-- The fixed-block residual at the outer iterate `x^k` is bounded by the
uniform cyclic coefficient times `sqrt Δk`. -/
private lemma CBPG.residual_le_sqrt_gap
    (k : ℕ) (j : Fin p) :
    let hcore := hproblem.toIsBlockProximalGradientProblem
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let F := f + separableSum g
    let Lmin := cbpg_min_block_stepsize Li
    let Lmax := cbpg_max_block_stepsize Li
    let Δk : ℝ := (F (outer k)).toReal - (F (outer (k + 1))).toReal
    ‖hcore.gradient_mapping Lmin j (outer k)‖ ≤
      ((Real.sqrt 2 / Real.sqrt (Lmin : ℝ)) *
          ((Lf : ℝ) + 2 * (Lmax : ℝ) + Real.sqrt ((Lmin : ℝ) * (Lmax : ℝ)))) *
        Real.sqrt Δk := by
  intro hcore outer F Lmin Lmax
  let stage (k m : ℕ) := cyclic_block_proximal_gradient_inner_iterate hproblem (outer k) m
  let toPiLp := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm
  dsimp
  have hΔ_nonneg :
      0 ≤ (F (outer k)).toReal - (F (outer (k + 1))).toReal := by
    exact (cbpg_objective_gap_real_bounds hproblem x0 k j).1
  have hxk_g :
      (outer k) ∈ effective_domain (separableSum g) := by
    simpa using cbpg_auxiliary_iterate_mem_effective_domain hproblem x0 k 0 (Nat.zero_le p)
  have hxk_int :
      (outer k) ∈ interior (effective_domain f) := by
    exact
      IsBlockProximalGradientProblem.mem_interior_effective_domain_of_mem_g_effective_domain
        hproblem.toIsBlockProximalGradientProblem
        hxk_g
  have hxstage_g :
      (stage k j.1) ∈ effective_domain (separableSum g) :=
    cbpg_auxiliary_iterate_mem_effective_domain hproblem x0 k j.1 (Nat.le_of_lt j.2)
  have hxstage_int :
      (stage k j.1) ∈ interior (effective_domain f) := by
    exact
      IsBlockProximalGradientProblem.mem_interior_effective_domain_of_mem_g_effective_domain
        hproblem.toIsBlockProximalGradientProblem
        hxstage_g
  have hcoord :
      stage k j.1 j = outer k j := by
    simpa using
      cbpg_auxiliary_iterate_apply_eq_outer_iterate hproblem x0 k j.1 j (Nat.le_refl _)
  have hsame :
      ‖hcore.gradient_mapping (Li j) j (outer k) - hcore.gradient_mapping (Li j) j (stage k j.1)‖ ≤
        ‖block_gradient j (outer k) - block_gradient j (stage k j.1)‖ := by
    exact
      BlockProximalGradientAssumptions.mapping_dist_le_of_eq_coord
        hproblem
        (Li j)
        j
        (outer k)
        (stage k j.1)
        hcoord.symm
  have hdrift :
      ‖hcore.gradient_mapping (Li j) j (outer k) - hcore.gradient_mapping (Li j) j (stage k j.1)‖ ≤
        (Lf : ℝ) *
          ((Real.sqrt 2 / Real.sqrt (Lmin : ℝ)) *
            Real.sqrt ((F (outer k)).toReal - (F (outer (k + 1))).toReal)) := by
    have hbase :
        ‖block_gradient j (outer k) - block_gradient j (stage k j.1)‖ ≤
          (Lf : ℝ) * ‖toPiLp (outer k) - toPiLp (stage k j.1)‖ :=
      cbpg_block_gradient_difference_le_lf_mul_toPiLp_norm
        hproblem
        j
        (outer k)
        (stage k j.1)
        hxk_int
        hxstage_int
    have hprefix :
        ‖toPiLp (outer k) - toPiLp (stage k j.1)‖ ≤ ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ :=
      CBPG.prefix_norm_le_outer_step hproblem x0 k j.1 (Nat.le_of_lt j.2)
    have houter :
        ‖toPiLp (outer k) - toPiLp (outer (k + 1))‖ ≤
          (Real.sqrt 2 / Real.sqrt (Lmin : ℝ)) *
            Real.sqrt ((F (outer k)).toReal - (F (outer (k + 1))).toReal) :=
      CBPG.outer_step_le_sqrt_gap hproblem x0 k
    have hLf_nonneg : 0 ≤ (Lf : ℝ) := by
      exact_mod_cast Lf.2
    exact hsame.trans <|
      hbase.trans <|
        (mul_le_mul_of_nonneg_left (hprefix.trans houter) hLf_nonneg)
  have hstage :
      ‖hcore.gradient_mapping (Li j) j (stage k j.1)‖ ≤
        Real.sqrt (2 * (Li j : ℝ)) *
          Real.sqrt ((F (outer k)).toReal - (F (outer (k + 1))).toReal) :=
    CBPG.stage_residual_le_sqrt_gap hproblem x0 k j
  have htri :
      ‖hcore.gradient_mapping (Li j) j (outer k)‖ ≤
        ‖hcore.gradient_mapping (Li j) j (outer k) - hcore.gradient_mapping (Li j) j (stage k j.1)‖ +
          ‖hcore.gradient_mapping (Li j) j (stage k j.1)‖ := by
    calc
      ‖hcore.gradient_mapping (Li j) j (outer k)‖ =
          ‖(hcore.gradient_mapping (Li j) j (outer k) - hcore.gradient_mapping (Li j) j (stage k j.1)) +
              hcore.gradient_mapping (Li j) j (stage k j.1)‖ := by
        congr 1
        abel_nf
      _ ≤ ‖hcore.gradient_mapping (Li j) j (outer k) - hcore.gradient_mapping (Li j) j (stage k j.1)‖ +
            ‖hcore.gradient_mapping (Li j) j (stage k j.1)‖ := by
        exact norm_add_le _ _
      _ = ‖hcore.gradient_mapping (Li j) j (outer k) - hcore.gradient_mapping (Li j) j (stage k j.1)‖ +
            ‖hcore.gradient_mapping (Li j) j (stage k j.1)‖ := by
          rfl
  let A : ℝ := Real.sqrt 2 / Real.sqrt (Lmin : ℝ)
  have hraw :
      ‖hcore.gradient_mapping (Li j) j (outer k)‖ ≤
        ((Lf : ℝ) * A + Real.sqrt (2 * (Li j : ℝ))) *
          Real.sqrt ((F (outer k)).toReal - (F (outer (k + 1))).toReal) := by
    -- Add the same-coordinate drift bound to the active-stage residual bound.
    have hsum := htri.trans (add_le_add hdrift hstage)
    simpa [A, mul_assoc, left_distrib, right_distrib, add_comm, add_left_comm, add_assoc] using hsum
  have hLj_le_max :
      (Li j : ℝ) ≤ (Lmax : ℝ) := by
    change Li j ≤ cbpg_max_block_stepsize Li
    rw [cbpg_max_block_stepsize_def]
    exact Finset.le_sup' (s := (Finset.univ : Finset (Fin p))) (f := Li) (Finset.mem_univ j)
  have hsqrt_term :
      Real.sqrt (2 * (Li j : ℝ)) ≤ A * Real.sqrt ((Lmin : ℝ) * (Lmax : ℝ)) := by
    calc
      Real.sqrt (2 * (Li j : ℝ)) = Real.sqrt 2 * Real.sqrt (Li j : ℝ) := by
        rw [Real.sqrt_mul (show 0 ≤ (2 : ℝ) by norm_num)]
      _ ≤ Real.sqrt 2 * Real.sqrt (Lmax : ℝ) := by
        gcongr
      _ = A * Real.sqrt ((Lmin : ℝ) * (Lmax : ℝ)) := by
        dsimp [A]
        rw [Real.sqrt_mul (show 0 ≤ (Lmin : ℝ) by
          exact le_of_lt (PosReal.coe_pos Lmin))]
        field_simp [Real.sqrt_ne_zero'.2 (PosReal.coe_pos Lmin)]
  have hcoeff :
      (Lf : ℝ) * A + Real.sqrt (2 * (Li j : ℝ)) ≤
        A * ((Lf : ℝ) + 2 * (Lmax : ℝ) + Real.sqrt ((Lmin : ℝ) * (Lmax : ℝ))) := by
    have hcoeff' :
        (Lf : ℝ) * A + Real.sqrt (2 * (Li j : ℝ)) ≤
          (Lf : ℝ) * A + A * Real.sqrt ((Lmin : ℝ) * (Lmax : ℝ)) := by
      exact add_le_add_right hsqrt_term ((Lf : ℝ) * A)
    have hA_nonneg : 0 ≤ A := by
      dsimp [A]
      exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hslack :
        0 ≤ A * (2 * (Lmax : ℝ)) := by
      have htwoLmax_nonneg : 0 ≤ 2 * (Lmax : ℝ) := by
        have hLmax_nonneg : 0 ≤ (Lmax : ℝ) := le_of_lt (PosReal.coe_pos Lmax)
        nlinarith
      exact mul_nonneg hA_nonneg htwoLmax_nonneg
    have htarget :
        (Lf : ℝ) * A + A * Real.sqrt ((Lmin : ℝ) * (Lmax : ℝ)) ≤
          A * ((Lf : ℝ) + 2 * (Lmax : ℝ) + Real.sqrt ((Lmin : ℝ) * (Lmax : ℝ))) := by
      nlinarith [hslack]
    exact hcoeff'.trans htarget
  have hbound_Li :
      ‖hcore.gradient_mapping (Li j) j (outer k)‖ ≤
        (A * ((Lf : ℝ) + 2 * (Lmax : ℝ) + Real.sqrt ((Lmin : ℝ) * (Lmax : ℝ)))) *
          Real.sqrt ((F (outer k)).toReal - (F (outer (k + 1))).toReal) := by
    exact hraw.trans (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _))
  have hLmin_le :
      Lmin ≤ Li j := by
    exact Finset.inf'_le (s := (Finset.univ : Finset (Fin p))) (f := Li) (Finset.mem_univ j)
  have hmono :
      ‖hcore.gradient_mapping Lmin j (outer k)‖ ≤ ‖hcore.gradient_mapping (Li j) j (outer k)‖ := by
    simpa using
      (BlockProximalGradient.block_partial_gradient_mapping_norm_monotone
        (g := g)
        (block_gradient := block_gradient)
        (hg_proper := hproblem.block_g_proper)
        (hg_closed := hproblem.block_g_closed)
        (hg_convex := hproblem.block_g_convex)
        (i := j)
        (Li j) Lmin hLmin_le (outer k))
  exact hmono.trans hbound_Li

/-- Each block of the residual tuple at `x^k` satisfies the real
sufficient-decrease inequality with the uniform cyclic constant `C`. -/
lemma CBPG.sufficient_decrease_per_block
    (k : ℕ) (j : Fin p) :
    let hcore := hproblem.toIsBlockProximalGradientProblem
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let F := f + separableSum g
    let Lmin := cbpg_min_block_stepsize Li
    (cbpg_sufficient_decrease_constant Lf Li) * ‖hcore.gradient_mapping Lmin j (outer k)‖ ^ (2 : ℕ) ≤
      ((F (outer k)).toReal - (F (outer (k + 1))).toReal) := by
  intro hcore outer F Lmin
  let Lmax := cbpg_max_block_stepsize Li
  let Δk : ℝ := (F (outer k)).toReal - (F (outer (k + 1))).toReal
  let A : ℝ := (Lf : ℝ) + 2 * (Lmax : ℝ) + Real.sqrt ((Lmin : ℝ) * (Lmax : ℝ))
  have hΔ_nonneg : 0 ≤ Δk := by
    exact (cbpg_objective_gap_real_bounds hproblem x0 k j).1
  have hnorm :
      ‖hcore.gradient_mapping Lmin j (outer k)‖ ≤
        ((Real.sqrt 2 / Real.sqrt (Lmin : ℝ)) * A) * Real.sqrt Δk := by
    exact CBPG.residual_le_sqrt_gap hproblem x0 k j
  have hsq :
      ‖hcore.gradient_mapping Lmin j (outer k)‖ ^ (2 : ℕ) ≤ ((2 / (Lmin : ℝ)) * A ^ (2 : ℕ)) * Δk := by
    have hsq_bound :=
      pow_le_pow_left₀ (norm_nonneg (hcore.gradient_mapping Lmin j (outer k))) hnorm 2
    have hratio_sq :
        (Real.sqrt 2 / Real.sqrt (Lmin : ℝ)) ^ (2 : ℕ) = 2 / (Lmin : ℝ) := by
      have hLmin_pos : 0 < (Lmin : ℝ) := PosReal.coe_pos Lmin
      rw [div_pow, Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num),
        Real.sq_sqrt (le_of_lt hLmin_pos)]
    have hcoeff_sq :
        (((Real.sqrt 2 / Real.sqrt (Lmin : ℝ)) * A) * Real.sqrt Δk) ^ (2 : ℕ) =
          ((2 / (Lmin : ℝ)) * A ^ (2 : ℕ)) * Δk := by
      calc
        (((Real.sqrt 2 / Real.sqrt (Lmin : ℝ)) * A) * Real.sqrt Δk) ^ (2 : ℕ) =
            (((Real.sqrt 2 / Real.sqrt (Lmin : ℝ)) * A) ^ (2 : ℕ)) *
              (Real.sqrt Δk) ^ (2 : ℕ) := by
          rw [mul_pow]
        _ = (((Real.sqrt 2 / Real.sqrt (Lmin : ℝ)) * A) ^ (2 : ℕ)) * Δk := by
          rw [Real.sq_sqrt hΔ_nonneg]
        _ = ((Real.sqrt 2 / Real.sqrt (Lmin : ℝ)) ^ (2 : ℕ) * A ^ (2 : ℕ)) * Δk := by
          rw [mul_pow]
        _ = ((2 / (Lmin : ℝ)) * A ^ (2 : ℕ)) * Δk := by
          rw [hratio_sq]
    rw [hcoeff_sq] at hsq_bound
    exact hsq_bound
  have hA_pos : 0 < A := by
    have hLf_nonneg : 0 ≤ (Lf : ℝ) := by exact_mod_cast Lf.2
    have htwoLmax_nonneg : 0 ≤ 2 * (Lmax : ℝ) := by
      have hLmax_nonneg : 0 ≤ (Lmax : ℝ) := le_of_lt (PosReal.coe_pos Lmax)
      nlinarith
    have hsqrt_pos : 0 < Real.sqrt ((Lmin : ℝ) * (Lmax : ℝ)) := by
      apply Real.sqrt_pos.2
      exact mul_pos (PosReal.coe_pos Lmin) (PosReal.coe_pos Lmax)
    dsimp [A]
    nlinarith
  have hconst_nonneg : 0 ≤ cbpg_sufficient_decrease_constant Lf Li := by
    rw [cbpg_sufficient_decrease_constant_def]
    exact div_nonneg (le_of_lt (PosReal.coe_pos Lmin)) (by positivity)
  have hconst_def :
      cbpg_sufficient_decrease_constant Lf Li = (Lmin : ℝ) / (2 * A ^ (2 : ℕ)) := by
    rfl
  have hconst_mul :
      cbpg_sufficient_decrease_constant Lf Li * ((2 / (Lmin : ℝ)) * A ^ (2 : ℕ)) = 1 := by
    rw [hconst_def]
    have hLmin_ne : (Lmin : ℝ) ≠ 0 := ne_of_gt (PosReal.coe_pos Lmin)
    have hA_ne : A ≠ 0 := hA_pos.ne'
    have hA_sq_ne : A ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 hA_ne
    field_simp [hLmin_ne, hA_sq_ne]
  -- Square the fixed-block norm bound, then cancel the textbook coefficient algebraically.
  calc
    (cbpg_sufficient_decrease_constant Lf Li) * ‖hcore.gradient_mapping Lmin j (outer k)‖ ^ (2 : ℕ) ≤
        (cbpg_sufficient_decrease_constant Lf Li) * (((2 / (Lmin : ℝ)) * A ^ (2 : ℕ)) * Δk) := by
      exact mul_le_mul_of_nonneg_left hsq hconst_nonneg
    _ = Δk := by
      calc
        (cbpg_sufficient_decrease_constant Lf Li) * (((2 / (Lmin : ℝ)) * A ^ (2 : ℕ)) * Δk) =
            (cbpg_sufficient_decrease_constant Lf Li * ((2 / (Lmin : ℝ)) * A ^ (2 : ℕ))) * Δk := by
          ring
        _ = Δk := by
          rw [hconst_mul, one_mul]

/-- Under the block proximal-gradient assumptions, each full cycle decreases the composite
objective by at least `C / p` times the squared block `L²` norm of the residual tuple at the
current outer iterate, evaluated with the minimum block parameter. Here
`C = L_min / (2 (L_f + 2 L_max + sqrt (L_min L_max))^2)`. -/
theorem cbpg_sufficient_decrease_gradient_mapping
    (k : ℕ) :
    let hcore := hproblem.toIsBlockProximalGradientProblem
    let outer := cyclic_block_proximal_gradient_method hproblem
      (hproblem.interior_effective_domain_point x0)
    let toPiLp := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm
    let F := f + separableSum g
    let Lmin := cbpg_min_block_stepsize Li
    let residual (k : ℕ) := fun j ↦ hcore.gradient_mapping Lmin j (outer k)
    F (outer k) - F (outer (k + 1)) ≥
      (((cbpg_sufficient_decrease_constant Lf Li / (p : ℝ)) *
          ‖toPiLp (residual k)‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  intro hcore outer toPiLp F Lmin residual
  let Δk : ℝ := (F (outer k)).toReal - (F (outer (k + 1))).toReal
  have hp_pos_nat : 0 < p := by
    simpa [Fintype.card_fin] using (Fintype.card_pos_iff.mpr ‹Nonempty (Fin p)›)
  have hp_pos : 0 < (p : ℝ) := by
    exact_mod_cast hp_pos_nat
  have hnorm_sq :
      ‖toPiLp (residual k)‖ ^ (2 : ℕ) =
        ∑ j : Fin p, ‖hcore.gradient_mapping Lmin j (outer k)‖ ^ (2 : ℕ) := by
    simpa [toPiLp, residual] using
      (PiLp.norm_sq_eq_of_L2 (fun j : Fin p ↦ Ei j) (toPiLp (residual k)))
  have hsum :
      (cbpg_sufficient_decrease_constant Lf Li) * ‖toPiLp (residual k)‖ ^ (2 : ℕ) ≤
        (p : ℝ) * Δk := by
    calc
      (cbpg_sufficient_decrease_constant Lf Li) * ‖toPiLp (residual k)‖ ^ (2 : ℕ) =
          (cbpg_sufficient_decrease_constant Lf Li) *
            ∑ j : Fin p, ‖hcore.gradient_mapping Lmin j (outer k)‖ ^ (2 : ℕ) := by
        rw [hnorm_sq]
      _ = ∑ j : Fin p,
            (cbpg_sufficient_decrease_constant Lf Li) * ‖hcore.gradient_mapping Lmin j (outer k)‖ ^ (2 : ℕ) := by
        rw [Finset.mul_sum]
      _ ≤ ∑ _j : Fin p, Δk := by
        refine Finset.sum_le_sum ?_
        intro j hj
        exact CBPG.sufficient_decrease_per_block hproblem x0 k j
      _ = (p : ℝ) * Δk := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hreal :
      (cbpg_sufficient_decrease_constant Lf Li / (p : ℝ)) * ‖toPiLp (residual k)‖ ^ (2 : ℕ) ≤ Δk := by
    have hdiv :
        ((cbpg_sufficient_decrease_constant Lf Li) * ‖toPiLp (residual k)‖ ^ (2 : ℕ)) /
            (p : ℝ) ≤
          Δk := by
      exact (div_le_iff₀ hp_pos).2 (by simpa [Δk, mul_comm, mul_left_comm, mul_assoc] using hsum)
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
  -- Rewrite the objective gap once as a real coercion and cast the summed real estimate to
  -- `EReal` only at the end.
  rw [cbpg_objective_gap_eq_coe_toReal_sub hproblem x0 k]
  exact EReal.coe_le_coe hreal

end
