/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Weiran Shi, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Analysis.Convex.Conjugate.Coordinate
public import ReasLib.Analysis.Convex.Softmax
public import Mathlib.LinearAlgebra.Matrix.Dual
public import ReasLib.LinearAlgebra.Matrix.Dual
public import ReasLib.Analysis.Convex.StdSimplexL1
public import ReasLib.Analysis.Convex.MulLog
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Complex.ExponentialBounds
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Fenchel conjugates of negative entropy

On a nonempty standard simplex, the sum of `xᵢ * log xᵢ`, extended by
positive infinity outside the simplex, has log-sum-exp as its Fenchel
conjugate. Softmax attains the defining supremum. The module also gives
strong convexity bounds for the ℓ¹ and ℓ² norms on the simplex. On the
nonnegative orthant without the simplex constraint, the separable negative
entropy has conjugate `∑ i, exp (y i - 1)`.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapters 4 and 5.
* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 16.
-/

@[expose] public section

open Matrix
open scoped BigOperators

noncomputable section

section

variable {n : ℕ}

/-- The sum `∑ i, x i * log (x i)` on the standard simplex, extended by `∞` outside it. -/
def negative_entropy_on_stdSimplex (n : ℕ) : (Fin n → ℝ) → EReal :=
  fun x ↦
    @ite EReal (x ∈ standardSimplex ℝ (Fin n)) (Classical.propDecidable _)
      ((∑ i, x i * Real.log (x i) : ℝ) : EReal)
      ⊤

/-- On simplex points, `negative_entropy_on_stdSimplex` is the finite negative-entropy sum. -/
@[simp] theorem negative_entropy_on_stdSimplex_of_mem
    {x : Fin n → ℝ} (hx : x ∈ standardSimplex ℝ (Fin n)) :
    negative_entropy_on_stdSimplex n x = ((∑ i, x i * Real.log (x i) : ℝ) : EReal) := by
  simp [negative_entropy_on_stdSimplex, hx]

/-- Outside the simplex, `negative_entropy_on_stdSimplex` is `∞`. -/
@[simp] theorem negative_entropy_on_stdSimplex_of_not_mem
    {x : Fin n → ℝ} (hx : x ∉ standardSimplex ℝ (Fin n)) :
    negative_entropy_on_stdSimplex n x = ⊤ := by
  simp [negative_entropy_on_stdSimplex, hx]

/-- The dot-product pairing minus the finite negative-entropy sum. -/
def negative_entropy_fenchel_objective
    (y x : Fin n → ℝ) : ℝ :=
  -entropy_linear_objective y x

/-- The Fenchel objective of negative entropy is the negative of the entropy-linear objective. -/
@[simp] theorem negative_entropy_fenchel_objective_eq_neg_entropy_linear_objective
    (y x : Fin n → ℝ) :
    negative_entropy_fenchel_objective y x = -entropy_linear_objective y x :=
  rfl

/-- On simplex points, the conjugate integrand agrees with the finite Fenchel objective. -/
private theorem negativeEntropyConjugateIntegrand_eq_fenchelObjective_of_mem
    (y : Fin n → ℝ) {x : Fin n → ℝ} (hx : x ∈ standardSimplex ℝ (Fin n)) :
    ((dotProductEquiv ℝ (Fin n) y x : EReal) - negative_entropy_on_stdSimplex n x) =
      ((negative_entropy_fenchel_objective y x : ℝ) : EReal) := by
  -- Rewrite the extended entropy to its finite simplex branch and combine the finite `EReal`
  -- terms into one real expression.
  rw [negative_entropy_on_stdSimplex_of_mem (n := n) hx, ← EReal.coe_sub]
  congr 1
  simp [negative_entropy_fenchel_objective, entropy_linear_objective, dotProduct, sub_eq_add_neg]

/-- Outside the simplex, the conjugate integrand equals `⊥`. -/
private theorem negativeEntropyConjugateIntegrand_eq_bot_of_not_mem
    (y : Fin n → ℝ) {x : Fin n → ℝ} (hx : x ∉ standardSimplex ℝ (Fin n)) :
    ((dotProductEquiv ℝ (Fin n) y x : EReal) - negative_entropy_on_stdSimplex n x) = ⊥ := by
  -- Outside the domain, the entropy extension is `⊤`, so subtracting it gives `⊥`.
  rw [negative_entropy_on_stdSimplex_of_not_mem (n := n) hx, EReal.sub_top]

-- Proof sketch: unfold `conjugate_function` and
-- `negative_entropy_on_stdSimplex`. For `x` outside the simplex, the term
-- `(dotProductEquiv ℝ (Fin n) y x : EReal) - ⊤` is `⊥`, so those points do not affect the
-- supremum. On the simplex, the affine-minus-entropy term is exactly the coercion of
-- `negative_entropy_fenchel_objective y x`, leaving the supremum over the simplex image.
/-- Evaluating the conjugate of the simplex negative entropy at `y` is the supremum of the finite
Fenchel objective over the standard simplex. -/
theorem negative_entropy_on_stdSimplex_conjugate_eq_sSup
    (y : Fin n → ℝ) :
    conjugate_function (negative_entropy_on_stdSimplex n)
        (dotProductEquiv ℝ (Fin n) y) =
      sSup
        ((fun x : Fin n → ℝ ↦
            ((negative_entropy_fenchel_objective y x : ℝ) : EReal)) ''
          standardSimplex ℝ (Fin n)) := by
  rw [conjugate_function_apply]
  apply le_antisymm
  · -- Restrict the ambient supremum to simplex points by collapsing the outside branch to `⊥`.
    refine sSup_le ?_
    rintro r ⟨x, rfl⟩
    by_cases hx : x ∈ standardSimplex ℝ (Fin n)
    · have himage :
          (((negative_entropy_fenchel_objective y x : ℝ) : EReal)) ∈
            ((fun x : Fin n → ℝ ↦ ((negative_entropy_fenchel_objective y x : ℝ) : EReal)) ''
              standardSimplex ℝ (Fin n)) :=
        Set.mem_image_of_mem _ hx
      exact
        (negativeEntropyConjugateIntegrand_eq_fenchelObjective_of_mem (n := n) (y := y) hx).le.trans
          (le_sSup himage)
    · simpa using
        (negativeEntropyConjugateIntegrand_eq_bot_of_not_mem (n := n) (y := y) hx).le.trans bot_le
  · -- Every simplex value already appears in the original conjugate range.
    refine sSup_le ?_
    rintro r ⟨x, hx, rfl⟩
    have hrange :
        (((negative_entropy_fenchel_objective y x : ℝ) : EReal)) ∈
          Set.range
            (fun x : Fin n → ℝ ↦
              ((dotProductEquiv ℝ (Fin n) y x : EReal) - negative_entropy_on_stdSimplex n x)) := by
      refine ⟨x, ?_⟩
      simpa using
        (negativeEntropyConjugateIntegrand_eq_fenchelObjective_of_mem (n := n) (y := y) hx)
    exact le_sSup hrange

-- Proof sketch: optimize `negative_entropy_fenchel_objective y` on the simplex using a Lagrange
-- multiplier for the constraint `∑ i, x i = 1`. The stationarity equations
-- `log (x i) = y i + λ - 1` yield `x i = c * exp (y i)`, and the simplex constraint forces
-- `c = (∑ j, exp (y j))⁻¹`, so the optimizer is exactly `softmax_point y`.
/-- The softmax point is a maximizer of the Fenchel objective of the negative entropy over the
standard simplex. -/
theorem softmax_point_isMaxOn_negative_entropy_fenchel_objective
    (y : Fin n → ℝ) :
    IsMaxOn (negative_entropy_fenchel_objective y) (standardSimplex ℝ (Fin n)) (softmax_point y) := by
  rw [isMaxOn_iff]
  intro x hx
  simpa using neg_le_neg (entropyLinearObjective_softmax_le y x hx)

-- Proof sketch: expand `negative_entropy_fenchel_objective` at `softmax_point y`, use
-- `log (softmax_point y i) = y i - log (∑ j, exp (y j))`, and then sum over the simplex identity
-- `∑ i, softmax_point y i = 1` to collapse the entropy terms. No nonemptiness assumption is
-- needed here: when `n = 0`, both sides reduce to `Real.log 0 = 0` by the empty-sum convention.
/-- The Fenchel objective at the softmax point equals the log-sum-exp of `y`. -/
theorem negative_entropy_fenchel_objective_softmax_eq_log_sum_exp
    (y : Fin n → ℝ) :
    negative_entropy_fenchel_objective y (softmax_point y) =
      Real.log (∑ j, Real.exp (y j)) := by
  cases n with
  | zero =>
      simp [negative_entropy_fenchel_objective, entropy_linear_objective, softmax_point]
  | succ n =>
      calc
        negative_entropy_fenchel_objective y (softmax_point y)
            = -entropy_linear_objective y (softmax_point y) := rfl
        _ = -(-Real.log (∑ j, Real.exp (y j))) := by
              rw [entropyLinearObjective_softmax_eq_negLogSumExp y]
        _ = Real.log (∑ j, Real.exp (y j)) := by simp

section

variable [NeZero n]

/-- In nonzero dimension, negative entropy on the standard simplex is proper: it never
takes the value `⊥` and is finite at the softmax point of the zero vector. -/
@[instance] theorem negative_entropy_on_stdSimplex_isProper :
    IsProperExtendedRealFunction (negative_entropy_on_stdSimplex n) := by
  refine ⟨?_, ?_⟩
  · -- The entropy extension only takes finite values on the simplex and `⊤` off it.
    intro x
    by_cases hx : x ∈ standardSimplex ℝ (Fin n)
    · rw [negative_entropy_on_stdSimplex_of_mem (n := n) hx]
      exact EReal.coe_ne_bot _
    · rw [negative_entropy_on_stdSimplex_of_not_mem (n := n) hx]
      exact top_ne_bot
  · -- The softmax point of the zero vector belongs to the simplex, so the value is finite there.
    refine ⟨softmax_point (fun _ : Fin n ↦ 0), ?_⟩
    simpa [effective_domain] using
      (show negative_entropy_on_stdSimplex n (softmax_point (fun _ : Fin n ↦ 0)) < ⊤ by
        rw [negative_entropy_on_stdSimplex_of_mem (n := n)
          (softmax_point_mem_stdSimplex (fun _ ↦ 0))]
        exact EReal.coe_lt_top _)

/-- In nonzero dimension, the simplex image of the finite Fenchel objective has its greatest
value at the softmax point. -/
private theorem negativeEntropyFenchelObjectiveImageIsGreatestAtSoftmax
    (y : Fin n → ℝ) :
    IsGreatest
      ((fun x : Fin n → ℝ ↦ ((negative_entropy_fenchel_objective y x : ℝ) : EReal)) ''
        standardSimplex ℝ (Fin n))
      (((negative_entropy_fenchel_objective y (softmax_point y) : ℝ) : EReal)) := by
  -- First record that the softmax value lies in the image set.
  refine ⟨?_, ?_⟩
  · exact ⟨softmax_point y, softmax_point_mem_stdSimplex y, rfl⟩
  · -- Then transport the real-valued `IsMaxOn` statement to the coerced `EReal` image.
    have hmax := softmax_point_isMaxOn_negative_entropy_fenchel_objective (n := n) (y := y)
    rw [isMaxOn_iff] at hmax
    rintro _ ⟨x, hx, rfl⟩
    simpa using hmax x hx

-- Proof sketch: rewrite the conjugate with `negative_entropy_on_stdSimplex_conjugate_eq_sSup`,
-- use `softmax_point_isMaxOn_negative_entropy_fenchel_objective` to identify that supremum with
-- the value at `softmax_point y`, and then apply
-- `negative_entropy_fenchel_objective_softmax_eq_log_sum_exp`.
/-- In nonzero dimension, the Fenchel conjugate of the negative entropy on the standard simplex
is the log-sum-exp function. -/
theorem negative_entropy_on_stdSimplex_conjugate_eq_log_sum_exp
    (y : Fin n → ℝ) :
    conjugate_function (negative_entropy_on_stdSimplex n)
        (dotProductEquiv ℝ (Fin n) y) =
      ((Real.log (∑ j, Real.exp (y j)) : ℝ) : EReal) := by
  -- Rewrite the conjugate as the supremum of the finite simplex image.
  rw [negative_entropy_on_stdSimplex_conjugate_eq_sSup]
  -- Replace the supremum by the softmax value using the attained-maximum package.
  rw [(negativeEntropyFenchelObjectiveImageIsGreatestAtSoftmax (n := n) y).csSup_eq]
  -- Evaluate the finite objective at the softmax point.
  simpa using congrArg (fun t : ℝ ↦ (t : EReal))
    (negative_entropy_fenchel_objective_softmax_eq_log_sum_exp (y := y))

end

end

/-- In positive dimension, the coordinate Fenchel conjugate of the sum of `x i * log (x i)`
on the standard simplex, extended by `⊤` off the simplex, is log-sum-exp. The entropy
sum uses the convention `0 * log 0 = 0`. -/
theorem ERealConvex.fenchelConjugate_negativeEntropy_eq_logSumExp {n : ℕ} (hn : 0 < n) :
    ERealConvex.fenchelConjugate (negative_entropy_on_stdSimplex n) =
      fun y : Fin n → ℝ => (Real.log (∑ j, Real.exp (y j)) : EReal) := by
  funext y
  rw [ERealConvex.fenchelConjugate_eq_conjugate_function]
  exact @negative_entropy_on_stdSimplex_conjugate_eq_log_sum_exp n ⟨ne_of_gt hn⟩ y

section

variable {n : ℕ}

/-- On the standard simplex, subtracting `α` times the squared L1 norm from negative entropy
subtracts the constant `α`. -/
@[simp] theorem negative_entropy_sub_alpha_l1Square_eq_sub_alpha_of_mem_stdSimplex
    (α : ℝ) {x : WithLp 1 (Fin n → ℝ)} (hx : x ∈ Set.preimage
      (WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) (standardSimplex ℝ (Fin n))) :
    (negative_entropy_on_stdSimplex n (WithLp.ofLp x)).toReal - α * ‖x‖ ^ (2 : ℕ) =
      (negative_entropy_on_stdSimplex n (WithLp.ofLp x)).toReal - α := by
  rw [l1_norm_sq_eq_one_of_mem_stdSimplex hx]
  ring

/-- The quadratic L1 shift of negative entropy agrees on the standard simplex with its constant
translate. -/
theorem negative_entropy_sub_alpha_l1Square_eqOn_sub_alpha_stdSimplex (α : ℝ) :
    Set.EqOn
      (fun x : WithLp 1 (Fin n → ℝ) ↦
        (negative_entropy_on_stdSimplex n (WithLp.ofLp x)).toReal - α * ‖x‖ ^ (2 : ℕ))
      (fun x : WithLp 1 (Fin n → ℝ) ↦ (negative_entropy_on_stdSimplex n (WithLp.ofLp x)).toReal - α)
      (Set.preimage (WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) (standardSimplex ℝ (Fin n))) := by
  intro x hx
  simpa using negative_entropy_sub_alpha_l1Square_eq_sub_alpha_of_mem_stdSimplex α hx

/-- Negative entropy remains convex on the standard simplex after subtracting any real multiple of
the squared L1 norm. -/
theorem negative_entropy_sub_alpha_l1Square_convexOn_stdSimplex (α : ℝ) :
    ConvexOn ℝ (Set.preimage (WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) (standardSimplex ℝ (Fin n)))
      (fun x : WithLp 1 (Fin n → ℝ) ↦
        (negative_entropy_on_stdSimplex n (WithLp.ofLp x)).toReal - α * ‖x‖ ^ (2 : ℕ)) := by
  have hbaseConvex :
      ConvexOn ℝ
        (Set.preimage (WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ)
          (standardSimplex ℝ (Fin n)))
        (fun x : WithLp 1 (Fin n → ℝ) ↦
          (negative_entropy_on_stdSimplex n (WithLp.ofLp x)).toReal) := by
    have hsum : ConvexOn ℝ (standardSimplex ℝ (Fin n))
        (fun x : Fin n → ℝ ↦ ∑ i, x i * Real.log (x i)) := by
      refine ⟨convex_standardSimplex ℝ (Fin n), ?_⟩
      intro x hx y hy a b ha hb hab
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, Finset.mul_sum] using
        (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
          Real.convexOn_mul_log.2 (hx.1 i) (hy.1 i) ha hb hab)
    refine (hsum.comp_linearMap
      (WithLp.linearEquiv 1 ℝ (Fin n → ℝ)).toLinearMap).congr ?_
    intro x hx
    change (∑ i, WithLp.ofLp x i * Real.log (WithLp.ofLp x i)) =
      (negative_entropy_on_stdSimplex n (WithLp.ofLp x)).toReal
    rw [negative_entropy_on_stdSimplex_of_mem (x := WithLp.ofLp x) hx]
    simp
  have htranslated :
      ConvexOn ℝ (Set.preimage (WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) (standardSimplex ℝ (Fin n)))
        (fun x : WithLp 1 (Fin n → ℝ) ↦ (negative_entropy_on_stdSimplex n (WithLp.ofLp x)).toReal - α) := by
    simpa [sub_eq_add_neg] using! hbaseConvex.add_const (-α)
  refine htranslated.congr ?_
  intro x hx
  symm
  exact negative_entropy_sub_alpha_l1Square_eq_sub_alpha_of_mem_stdSimplex (n := n) α hx

/-- Negative entropy vanishes at each vertex of the standard simplex. -/
lemma entropyValue_singleVertex (i : Fin n) :
    (negative_entropy_on_stdSimplex n (Pi.single i (1 : ℝ))).toReal = 0 := by
  rw [negative_entropy_on_stdSimplex_of_mem (single_mem_standardSimplex ℝ i)]
  simp only [EReal.toReal_coe]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hij
    simp [Pi.single_eq_of_ne hij]
  · simp

/-- The negative entropy of the midpoint of two distinct simplex vertices is `-Real.log 2`. -/
lemma entropyValue_twoVertexMidpoint
    (i0 i1 : Fin n) (h01 : i0 ≠ i1) :
    (negative_entropy_on_stdSimplex n
      (WithLp.ofLp ((1 / 2 : ℝ) • (PiLp.single 1 i0 (1 : ℝ) : WithLp 1 (Fin n → ℝ)) +
        (1 / 2 : ℝ) • (PiLp.single 1 i1 (1 : ℝ) : WithLp 1 (Fin n → ℝ))))).toReal = - Real.log 2 := by
  let m : WithLp 1 (Fin n → ℝ) :=
    (1 / 2 : ℝ) • (PiLp.single 1 i0 (1 : ℝ) : WithLp 1 (Fin n → ℝ)) +
      (1 / 2 : ℝ) • (PiLp.single 1 i1 (1 : ℝ) : WithLp 1 (Fin n → ℝ))
  have hm : WithLp.ofLp m ∈ (standardSimplex ℝ (Fin n)) := by
    simpa [m, WithLp.ofLp_add, WithLp.ofLp_smul] using
      (convex_standardSimplex (𝕜 := ℝ) (ι := Fin n))
        (single_mem_standardSimplex ℝ i0) (single_mem_standardSimplex ℝ i1)
        (by norm_num) (by norm_num) (by norm_num)
  rw [show
      (negative_entropy_on_stdSimplex n
        (WithLp.ofLp ((1 / 2 : ℝ) • (PiLp.single 1 i0 (1 : ℝ) : WithLp 1 (Fin n → ℝ)) +
          (1 / 2 : ℝ) • (PiLp.single 1 i1 (1 : ℝ) : WithLp 1 (Fin n → ℝ))))).toReal =
        (negative_entropy_on_stdSimplex n (WithLp.ofLp m)).toReal by rfl]
  rw [negative_entropy_on_stdSimplex_of_mem hm]
  simp only [EReal.toReal_coe]
  have hsplit :
      (∑ j : Fin n, m.ofLp j * Real.log (m.ofLp j)) =
        Finset.sum (Finset.univ.erase i0) (fun j ↦ m.ofLp j * Real.log (m.ofLp j)) +
          m.ofLp i0 * Real.log (m.ofLp i0) := by
    exact
      (Finset.sum_erase_add
        (s := Finset.univ) (a := i0)
        (f := fun j : Fin n ↦ m.ofLp j * Real.log (m.ofLp j))
        (Finset.mem_univ i0)).symm
  rw [hsplit]
  rw [Finset.sum_eq_single_of_mem i1]
  · have hi0 : m i0 = (1 / 2 : ℝ) := by
      simpa [m] using twoVertexMidpoint_apply (n := n) i0 i1 h01 i0
    have hi1 : m i1 = (1 / 2 : ℝ) := by
      dsimp [m]
      simp [h01]
    rw [hi0, hi1]
    have hlog : Real.log (1 / 2 : ℝ) = - Real.log 2 := by
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
    rw [hlog]
    ring
  · exact Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
  · intro j hj hjne
    have hj0 : j ≠ i0 := (Finset.mem_erase.mp hj).1
    have hj1 : j ≠ i1 := hjne
    have hj : m j = 0 := by
      have hcoord := twoVertexMidpoint_apply (n := n) i0 i1 h01 j
      rw [ite_eq_right (by exact fun h ↦ h.elim hj0 hj1)] at hcoord
      exact hcoord
    simp [hj]

/-- In dimension greater than one, negative entropy minus twice the squared L1 norm is not strongly
convex with modulus two on the standard simplex. -/
lemma not_two_strongConvexOn_negative_entropy_sub_two_l1Square
    (hn : 1 < n) :
    ¬ StrongConvexOn (Set.preimage (WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) (standardSimplex ℝ (Fin n))) 2
        (fun x : WithLp 1 (Fin n → ℝ) ↦
          (negative_entropy_on_stdSimplex n (WithLp.ofLp x)).toReal - 2 * ‖x‖ ^ (2 : ℕ)) := by
  intro hstrong
  let g : WithLp 1 (Fin n → ℝ) → ℝ := fun x ↦
    (negative_entropy_on_stdSimplex n (WithLp.ofLp x)).toReal - 2 * ‖x‖ ^ (2 : ℕ)
  have hstrong' : StrongConvexOn (Set.preimage (WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) (standardSimplex ℝ (Fin n))) 2 g := by
    simpa [g] using hstrong
  let i0 : Fin n := ⟨0, lt_trans (by norm_num) hn⟩
  let i1 : Fin n := ⟨1, hn⟩
  let e0 : WithLp 1 (Fin n → ℝ) := PiLp.single 1 i0 (1 : ℝ)
  let e1 : WithLp 1 (Fin n → ℝ) := PiLp.single 1 i1 (1 : ℝ)
  let m : WithLp 1 (Fin n → ℝ) := (1 / 2 : ℝ) • e0 + (1 / 2 : ℝ) • e1
  have h01 : i0 ≠ i1 := by
    intro h
    have : (0 : ℕ) = 1 := by
      simpa [i0, i1] using congrArg Fin.val h
    norm_num at this
  have he0 : e0 ∈ (Set.preimage (WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) (standardSimplex ℝ (Fin n))) := by
    simpa [e0] using (single_mem_standardSimplex ℝ i0)
  have he1 : e1 ∈ (Set.preimage (WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) (standardSimplex ℝ (Fin n))) := by
    simpa [e1] using (single_mem_standardSimplex ℝ i1)
  have hm : m ∈ (Set.preimage (WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) (standardSimplex ℝ (Fin n))) := by
    simpa [m, e0, e1, WithLp.ofLp_add, WithLp.ofLp_smul] using
      (convex_standardSimplex (𝕜 := ℝ) (ι := Fin n)) he0 he1
        (by norm_num) (by norm_num) (by norm_num)
  have hg0 : g e0 = -2 := by
    dsimp [g]
    rw [negative_entropy_sub_alpha_l1Square_eq_sub_alpha_of_mem_stdSimplex (n := n) 2 he0]
    rw [show
      (negative_entropy_on_stdSimplex n (WithLp.ofLp e0)).toReal =
        (negative_entropy_on_stdSimplex n (Pi.single i0 (1 : ℝ))).toReal by
          simp [e0]]
    rw [entropyValue_singleVertex (n := n) i0]
    norm_num
  have hg1 : g e1 = -2 := by
    dsimp [g]
    rw [negative_entropy_sub_alpha_l1Square_eq_sub_alpha_of_mem_stdSimplex (n := n) 2 he1]
    rw [show
      (negative_entropy_on_stdSimplex n (WithLp.ofLp e1)).toReal =
        (negative_entropy_on_stdSimplex n (Pi.single i1 (1 : ℝ))).toReal by
          simp [e1]]
    rw [entropyValue_singleVertex (n := n) i1]
    norm_num
  have hgm : g m = - Real.log 2 - 2 := by
    dsimp [g]
    rw [negative_entropy_sub_alpha_l1Square_eq_sub_alpha_of_mem_stdSimplex (n := n) 2 hm]
    rw [show
      (negative_entropy_on_stdSimplex n (WithLp.ofLp m)).toReal =
        (negative_entropy_on_stdSimplex n
          (WithLp.ofLp ((1 / 2 : ℝ) • (PiLp.single 1 i0 (1 : ℝ) : WithLp 1 (Fin n → ℝ)) +
            (1 / 2 : ℝ) • (PiLp.single 1 i1 (1 : ℝ) : WithLp 1 (Fin n → ℝ))))).toReal by
          simp [m, e0, e1]]
    rw [entropyValue_twoVertexMidpoint (n := n) i0 i1 h01]
  have hdist : ‖e0 - e1‖ = 2 := by
    simpa [e0, e1] using l1Norm_twoVertexDifference (n := n) i0 i1 h01
  have hineq :
      g m ≤
        (1 / 2 : ℝ) * g e0 + (1 / 2 : ℝ) * g e1 -
          (1 / 2 : ℝ) * (1 / 2 : ℝ) * ((2 : ℝ) / 2 * ‖e0 - e1‖ ^ (2 : ℕ)) := by
    simpa [g, m, smul_eq_mul] using
      hstrong'.2 he0 he1 (by norm_num) (by norm_num) (by norm_num)
  rw [hg0, hg1, hgm, hdist] at hineq
  have hlog_ge : 1 ≤ Real.log 2 := by
    nlinarith [hineq]
  nlinarith [hlog_ge, Real.log_two_lt_d9]

/-- In dimension greater than one, the quadratic L1 shifts of negative entropy do not all have
strong-convexity modulus equal to their positive shift parameter. -/
theorem not_forall_pos_strongConvexOn_negative_entropy_sub_alpha_l1Square
    (hn : 1 < n) :
    ¬ ∀ α > 0,
      StrongConvexOn (Set.preimage (WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) (standardSimplex ℝ (Fin n))) α
        (fun x : WithLp 1 (Fin n → ℝ) ↦
          (negative_entropy_on_stdSimplex n (WithLp.ofLp x)).toReal - α * ‖x‖ ^ (2 : ℕ)) := by
  intro hα
  exact
    not_two_strongConvexOn_negative_entropy_sub_two_l1Square (n := n) hn
      (hα 2 (by norm_num))

end

section

variable {n : ℕ}

/-- On the standard simplex, the real value of extended negative entropy is the sum of the coordinate entropies. -/
@[simp] theorem negative_entropy_on_stdSimplex_toReal_of_mem
    {x : Fin n → ℝ} (hx : x ∈ (standardSimplex ℝ (Fin n))) :
    (negative_entropy_on_stdSimplex n x).toReal = ∑ i, x i * Real.log (x i) := by
  rw [negative_entropy_on_stdSimplex_of_mem hx]
  simp

/-- The negative-entropy Jensen gap on the standard simplex bounds half the weighted sum of squared coordinate differences. -/
lemma entropyJensenGap_ge_l2Square
    {x y : Fin n → ℝ} (hx : x ∈ (standardSimplex ℝ (Fin n))) (hy : y ∈ (standardSimplex ℝ (Fin n))) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (negative_entropy_on_stdSimplex n (a • x + b • y)).toReal +
        (a * b / 2) * ∑ i, (x i - y i) ^ (2 : ℕ) ≤
      a * (negative_entropy_on_stdSimplex n x).toReal +
        b * (negative_entropy_on_stdSimplex n y).toReal := by
  -- First place every entropy term on the simplex branch and record that the convex combination
  -- stays in the simplex.
  have hxy : a • x + b • y ∈ (standardSimplex ℝ (Fin n)) :=
    (convex_standardSimplex (𝕜 := ℝ) (ι := Fin n)) hx hy ha hb hab
  rw [negative_entropy_on_stdSimplex_toReal_of_mem hxy]
  rw [negative_entropy_on_stdSimplex_toReal_of_mem hx]
  rw [negative_entropy_on_stdSimplex_toReal_of_mem hy]
  -- Each coordinate of a simplex point belongs to `[0,1]`, so the scalar bridge applies pointwise.
  have hcoord :
      ∀ i : Fin n,
        (((a * x i + b * y i) * Real.log (a * x i + b * y i)) +
            (a * b / 2) * (x i - y i) ^ (2 : ℕ)) ≤
          a * (x i * Real.log (x i)) + b * (y i * Real.log (y i)) := by
    intro i
    exact
      coordEntropyGap_ge_weightedSquareDefect
        (u := x i) (v := y i)
        (mem_Icc_of_mem_standardSimplex hx i)
        (mem_Icc_of_mem_standardSimplex hy i)
        ha hb hab
  -- Summing the coordinate inequalities gives the raw Euclidean Jensen gap.
  have hsum :
      ∑ i, (((a * x i + b * y i) * Real.log (a * x i + b * y i)) +
        (a * b / 2) * (x i - y i) ^ (2 : ℕ)) ≤
        ∑ i, (a * (x i * Real.log (x i)) + b * (y i * Real.log (y i))) := by
    exact Finset.sum_le_sum fun i _ ↦ hcoord i
  calc
    ∑ i, (a • x + b • y) i * Real.log ((a • x + b • y) i) + (a * b / 2) * ∑ i, (x i - y i) ^ (2 : ℕ)
        = ∑ i, (((a * x i + b * y i) * Real.log (a * x i + b * y i)) +
            (a * b / 2) * (x i - y i) ^ (2 : ℕ)) := by
            simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ i, (a * (x i * Real.log (x i)) + b * (y i * Real.log (y i))) := hsum
    _ = a * ∑ i, x i * Real.log (x i) + b * ∑ i, y i * Real.log (y i) := by
          simp [Finset.sum_add_distrib, Finset.mul_sum]

/-- Restricting the entropy sum along a simplex segment to its active support preserves the sum for every real parameter. -/
private lemma segmentEntropySum_eq_fullEntropySum
    {x y : Fin n → ℝ} (hx : x ∈ (standardSimplex ℝ (Fin n))) (hy : y ∈ (standardSimplex ℝ (Fin n))) (t : ℝ) :
    Finset.sum (Finset.univ.filter (fun i ↦ x i + y i ≠ 0))
      (fun i ↦ (((1 - t) * x i + t * y i) * Real.log ((1 - t) * x i + t * y i))) =
      ∑ i : Fin n, (((1 - t) * x i + t * y i) * Real.log ((1 - t) * x i + t * y i)) := by
  -- Split `Finset.univ` into the active support and its zero complement.
  have hzero :
      Finset.sum (Finset.univ.filter (fun i ↦ ¬ (x i + y i ≠ 0)))
        (fun i ↦ (((1 - t) * x i + t * y i) * Real.log ((1 - t) * x i + t * y i))) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    have hxy : x i + y i = 0 := by
      simpa using (Finset.mem_filter.mp hi).2
    rcases simplexCoords_eq_zero_of_add_eq_zero hx hy hxy with ⟨hx0, hy0⟩
    simp [hx0, hy0]
  have hsplit :=
    Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ) (p := fun i : Fin n ↦ x i + y i ≠ 0)
      (f := fun i : Fin n ↦ (((1 - t) * x i + t * y i) * Real.log ((1 - t) * x i + t * y i)))
  rw [hzero, add_zero] at hsplit
  simpa using hsplit

/-- On the active support of a simplex segment, the coordinate entropy has the logarithmic first derivative and reciprocal-coordinate second derivative. -/
private lemma segmentCoordMulLog_hasDerivWithinAt2
    {x y : Fin n → ℝ} (hx : x ∈ (standardSimplex ℝ (Fin n))) (hy : y ∈ (standardSimplex ℝ (Fin n))) {i : Fin n}
    (hi : i ∈ Finset.univ.filter (fun j ↦ x j + y j ≠ 0))
    {t : ℝ} (ht : t ∈ interior (Set.Icc (0 : ℝ) 1)) :
    HasDerivWithinAt
        (fun u : ℝ ↦
          (((1 - u) * x i + u * y i) * Real.log ((1 - u) * x i + u * y i)))
        ((Real.log ((1 - t) * x i + t * y i) + 1) * (y i - x i))
        (interior (Set.Icc (0 : ℝ) 1)) t
      ∧
      HasDerivWithinAt
        (fun u : ℝ ↦ (Real.log ((1 - u) * x i + u * y i) + 1) * (y i - x i))
        ((y i - x i) ^ (2 : ℕ) / ((1 - t) * x i + t * y i))
        (interior (Set.Icc (0 : ℝ) 1)) t := by
  have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by
    simpa [interior_Icc] using ht
  have hpos :
      0 < (1 - t) * x i + t * y i := segmentCoordinate_pos_of_mem_support hx hy ht' hi
  have hne : (1 - t) * x i + t * y i ≠ 0 := hpos.ne'
  have hsegment :
      HasDerivWithinAt
        (fun u : ℝ ↦ (1 - u) * x i + u * y i)
        (y i - x i)
        (interior (Set.Icc (0 : ℝ) 1)) t := by
    -- Differentiate the affine coordinate map once and reuse it in both derivative formulas.
    have hsegmentAt :
        HasDerivAt (fun u : ℝ ↦ (1 - u) * x i + u * y i) (y i - x i) t := by
      have hleft : HasDerivAt (fun u : ℝ ↦ (1 - u) * x i) (-x i) t := by
        simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using
          (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (x i))
      have hright : HasDerivAt (fun u : ℝ ↦ u * y i) (y i) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).mul_const (y i))
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using! hleft.add hright
    exact hsegmentAt.hasDerivWithinAt
  constructor
  · -- Compose `u ↦ u log u` with the affine segment coordinate.
    have hMulLog :
        HasDerivAt (fun u : ℝ ↦ u * Real.log u)
          (Real.log ((1 - t) * x i + t * y i) + 1)
          ((1 - t) * x i + t * y i) := Real.hasDerivAt_mul_log hne
    simpa using! hMulLog.comp_hasDerivWithinAt t hsegment
  · -- Differentiate the logarithmic gradient factor and keep the constant direction outside.
    have hLog :
        HasDerivAt (fun u : ℝ ↦ Real.log u + 1)
          (((1 - t) * x i + t * y i)⁻¹)
          ((1 - t) * x i + t * y i) := by
      simpa using (Real.hasDerivAt_log hne).add_const (1 : ℝ)
    have hlogComp :
        HasDerivWithinAt
          (fun u : ℝ ↦ Real.log ((1 - u) * x i + u * y i))
          ((((1 - t) * x i + t * y i)⁻¹) * (y i - x i))
          (interior (Set.Icc (0 : ℝ) 1)) t := by
      simpa using! (Real.hasDerivAt_log hne).comp_hasDerivWithinAt t hsegment
    have hcomp :
        HasDerivWithinAt
          (fun u : ℝ ↦ Real.log ((1 - u) * x i + u * y i) + 1)
          ((((1 - t) * x i + t * y i)⁻¹) * (y i - x i))
          (interior (Set.Icc (0 : ℝ) 1)) t := by
      simpa using hlogComp.add_const (1 : ℝ)
    simpa [pow_two, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      hcomp.mul_const (y i - x i)

/-- The entropy along a simplex segment, corrected by half the squared L1 displacement times `t * (1 - t)`, is convex on the unit interval. -/
private lemma entropySliceConvexOn_activeSupport
    {x y : Fin n → ℝ} (hx : x ∈ (standardSimplex ℝ (Fin n))) (hy : y ∈ (standardSimplex ℝ (Fin n))) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun t : ℝ ↦
        Finset.sum (Finset.univ.filter (fun i ↦ x i + y i ≠ 0))
          (fun i ↦ (((1 - t) * x i + t * y i) * Real.log ((1 - t) * x i + t * y i))) +
          (t * (1 - t) / 2) * (∑ i : Fin n, |x i - y i|) ^ (2 : ℕ)) := by
  let s : Finset (Fin n) := Finset.univ.filter (fun i ↦ x i + y i ≠ 0)
  let Lsq : ℝ := (∑ i : Fin n, |x i - y i|) ^ (2 : ℕ)
  refine
    convexOn_of_hasDerivWithinAt2_nonneg
      (D := Set.Icc (0 : ℝ) 1)
      (f := fun t : ℝ ↦
        Finset.sum s (fun i ↦ (((1 - t) * x i + t * y i) * Real.log ((1 - t) * x i + t * y i))) +
          (t * (1 - t) / 2) * Lsq)
      (f' := fun t : ℝ ↦
        Finset.sum s
          (fun i ↦ (Real.log ((1 - t) * x i + t * y i) + 1) * (y i - x i)) +
          ((1 - 2 * t) / 2) * Lsq)
      (f'' := fun t : ℝ ↦
        Finset.sum s (fun i ↦ (y i - x i) ^ (2 : ℕ) / ((1 - t) * x i + t * y i)) - Lsq)
      (convex_Icc (0 : ℝ) 1) ?_ ?_ ?_ ?_
  · -- Continuity is coordinatewise: each entropy summand is continuous, and so is the quadratic
    -- correction.
    have hsum :
        ContinuousOn
          (fun t : ℝ ↦
            Finset.sum s
              (fun i ↦ (((1 - t) * x i + t * y i) * Real.log ((1 - t) * x i + t * y i))))
          (Set.Icc (0 : ℝ) 1) := by
      refine continuousOn_finsetSum _ ?_
      intro i hi
      have hsegmentCont : Continuous fun u : ℝ ↦ (1 - u) * x i + u * y i := by
        continuity
      simpa using (Real.Continuous.mul_log hsegmentCont).continuousOn
    have hquad : ContinuousOn (fun t : ℝ ↦ (t * (1 - t) / 2) * Lsq) (Set.Icc (0 : ℝ) 1) := by
      have hquadCont : Continuous fun t : ℝ ↦ (t * (1 - t) / 2) * Lsq := by
        continuity
      exact hquadCont.continuousOn
    simpa [s, Lsq] using! hsum.add hquad
  · intro t ht
    -- Sum the coordinate derivatives and add the explicit quadratic correction derivative.
    have hsum :
        HasDerivWithinAt
          (fun u : ℝ ↦
            Finset.sum s
              (fun i ↦ (((1 - u) * x i + u * y i) * Real.log ((1 - u) * x i + u * y i))))
          (Finset.sum s
            (fun i ↦ (Real.log ((1 - t) * x i + t * y i) + 1) * (y i - x i)))
          (interior (Set.Icc (0 : ℝ) 1)) t := by
      have hsumFun :
          Finset.sum s
              (fun i ↦ fun u : ℝ ↦
                (((1 - u) * x i + u * y i) * Real.log ((1 - u) * x i + u * y i))) =
            fun u : ℝ ↦
              Finset.sum s
                (fun i ↦ (((1 - u) * x i + u * y i) * Real.log ((1 - u) * x i + u * y i))) := by
        funext u
        simp [Finset.sum_apply]
      have hsumRaw :
          HasDerivWithinAt
            (Finset.sum s
              (fun i ↦ fun u : ℝ ↦
                (((1 - u) * x i + u * y i) * Real.log ((1 - u) * x i + u * y i))))
            (Finset.sum s
              (fun i ↦ (Real.log ((1 - t) * x i + t * y i) + 1) * (y i - x i)))
            (interior (Set.Icc (0 : ℝ) 1)) t :=
        HasDerivWithinAt.sum
          (u := s)
          (s := interior (Set.Icc (0 : ℝ) 1))
          (x := t)
          (A := fun i u ↦ (((1 - u) * x i + u * y i) * Real.log ((1 - u) * x i + u * y i)))
          (A' := fun i ↦ (Real.log ((1 - t) * x i + t * y i) + 1) * (y i - x i))
          (fun i hi ↦
            (segmentCoordMulLog_hasDerivWithinAt2 hx hy
              (show i ∈ s by simpa [s] using hi) ht).1)
      rw [hsumFun] at hsumRaw
      exact hsumRaw
    have hquad :
        HasDerivWithinAt
          (fun u : ℝ ↦ (u * (1 - u) / 2) * Lsq)
          (((1 - 2 * t) / 2) * Lsq)
          (interior (Set.Icc (0 : ℝ) 1)) t := by
      -- Differentiate the scalar quadratic correction explicitly.
      have hquadAt :
          HasDerivAt
            (fun u : ℝ ↦ (u * (1 - u) / 2) * Lsq)
            (((1 - 2 * t) / 2) * Lsq) t := by
        have hbase :
            HasDerivAt (fun u : ℝ ↦ u * (1 - u) / 2) ((1 - 2 * t) / 2) t := by
          have hmul : HasDerivAt (fun u : ℝ ↦ u * (1 - u)) (1 - 2 * t) t := by
            have hsub : HasDerivAt (fun u : ℝ ↦ u - u ^ (2 : ℕ)) (1 - 2 * t) t := by
              simpa [pow_two, mul_comm, mul_left_comm, mul_assoc] using!
                (hasDerivAt_id t).sub ((hasDerivAt_id t).pow 2)
            convert hsub using 1
            funext u
            ring
          simpa using hmul.div_const (2 : ℝ)
        simpa using hbase.mul_const Lsq
      simpa using hquadAt.hasDerivWithinAt
    simpa [s, Lsq] using! hsum.add hquad
  · intro t ht
    -- Differentiate the first-derivative formula once more and record the constant second
    -- derivative of the quadratic correction.
    have hsum :
        HasDerivWithinAt
          (fun u : ℝ ↦
            Finset.sum s
              (fun i ↦ (Real.log ((1 - u) * x i + u * y i) + 1) * (y i - x i)))
          (Finset.sum s (fun i ↦ (y i - x i) ^ (2 : ℕ) / ((1 - t) * x i + t * y i)))
          (interior (Set.Icc (0 : ℝ) 1)) t := by
      have hsumFun :
          Finset.sum s
              (fun i ↦ fun u : ℝ ↦ (Real.log ((1 - u) * x i + u * y i) + 1) * (y i - x i)) =
            fun u : ℝ ↦
              Finset.sum s (fun i ↦ (Real.log ((1 - u) * x i + u * y i) + 1) * (y i - x i)) := by
        funext u
        simp [Finset.sum_apply]
      have hsumRaw :
          HasDerivWithinAt
            (Finset.sum s
              (fun i ↦ fun u : ℝ ↦ (Real.log ((1 - u) * x i + u * y i) + 1) * (y i - x i)))
            (Finset.sum s (fun i ↦ (y i - x i) ^ (2 : ℕ) / ((1 - t) * x i + t * y i)))
            (interior (Set.Icc (0 : ℝ) 1)) t :=
        HasDerivWithinAt.sum
          (u := s)
          (s := interior (Set.Icc (0 : ℝ) 1))
          (x := t)
          (A := fun i u ↦ (Real.log ((1 - u) * x i + u * y i) + 1) * (y i - x i))
          (A' := fun i ↦ (y i - x i) ^ (2 : ℕ) / ((1 - t) * x i + t * y i))
          (fun i hi ↦
            (segmentCoordMulLog_hasDerivWithinAt2 hx hy
              (show i ∈ s by simpa [s] using hi) ht).2)
      rw [hsumFun] at hsumRaw
      exact hsumRaw
    have hquad :
        HasDerivWithinAt
          (fun u : ℝ ↦ ((1 - 2 * u) / 2) * Lsq)
          (-Lsq)
          (interior (Set.Icc (0 : ℝ) 1)) t := by
      -- The derivative of `((1 - 2u) / 2) * Lsq` is the constant `-Lsq`.
      have hquadAt :
          HasDerivAt (fun u : ℝ ↦ ((1 - 2 * u) / 2) * Lsq) (-Lsq) t := by
        have hbase : HasDerivAt (fun u : ℝ ↦ (1 - 2 * u) / 2) (-1) t := by
          have hnum : HasDerivAt (fun u : ℝ ↦ 1 - 2 * u) (-2) t := by
            simpa [two_mul, mul_comm, mul_left_comm, mul_assoc] using!
              (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul (2 : ℝ))
          simpa using hnum.div_const (2 : ℝ)
        simpa using hbase.mul_const Lsq
      simpa using hquadAt.hasDerivWithinAt
    simpa [s, Lsq, sub_eq_add_neg] using! hsum.add hquad
  · intro t ht
    have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by
      simpa [interior_Icc] using ht
    have hbound :=
      weightedL1Square_le_segmentReciprocalForm (n := n) (x := x) (y := y) hx hy ht'
    -- Rewrite the reciprocal-form bound into the precise second-derivative normal form.
    have hrewrite :
        Finset.sum s (fun i ↦ (y i - x i) ^ (2 : ℕ) / ((1 - t) * x i + t * y i))
          =
        Finset.sum (Finset.univ.filter (fun i ↦ x i + y i ≠ 0))
          (fun i ↦ |y i - x i| ^ (2 : ℕ) / ((1 - t) * x i + t * y i)) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [sq_abs]
    change 0 ≤ Finset.sum s (fun i ↦ (y i - x i) ^ (2 : ℕ) / ((1 - t) * x i + t * y i)) - Lsq
    rw [show Lsq = (∑ i : Fin n, |y i - x i|) ^ (2 : ℕ) by
        simp [Lsq, abs_sub_comm], hrewrite]
    exact sub_nonneg.mpr hbound

/-- The negative-entropy Jensen gap on the standard simplex bounds half the weighted squared L1 displacement. -/
lemma entropyJensenGap_ge_l1Square
    {x y : Fin n → ℝ} (hx : x ∈ (standardSimplex ℝ (Fin n))) (hy : y ∈ (standardSimplex ℝ (Fin n))) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (negative_entropy_on_stdSimplex n (a • x + b • y)).toReal +
        (a * b / 2) * (∑ i : Fin n, |x i - y i|) ^ (2 : ℕ) ≤
      a * (negative_entropy_on_stdSimplex n x).toReal +
        b * (negative_entropy_on_stdSimplex n y).toReal := by
  let s : Finset (Fin n) := Finset.univ.filter (fun i ↦ x i + y i ≠ 0)
  let Lsq : ℝ := (∑ i : Fin n, |x i - y i|) ^ (2 : ℕ)
  let φ : ℝ → ℝ := fun t : ℝ ↦
    Finset.sum s
      (fun i ↦ (((1 - t) * x i + t * y i) * Real.log ((1 - t) * x i + t * y i))) +
      (t * (1 - t) / 2) * Lsq
  have ha' : a = 1 - b := by
    linarith
  have hxy : a • x + b • y ∈ (standardSimplex ℝ (Fin n)) :=
    (convex_standardSimplex (𝕜 := ℝ) (ι := Fin n)) hx hy ha hb hab
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ := by
    -- Use the corrected slice convexity statement proved on the fixed active support.
    simpa [φ, s, Lsq] using entropySliceConvexOn_activeSupport (n := n) hx hy
  have hphi : φ b ≤ a * φ 0 + b * φ 1 := by
    simpa [φ, smul_eq_mul] using hconv.2 (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp)
      (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp) ha hb hab
  have hphi' :
      (negative_entropy_on_stdSimplex n (a • x + b • y)).toReal + (b * (1 - b) / 2) * Lsq ≤
        a * (negative_entropy_on_stdSimplex n x).toReal +
          b * (negative_entropy_on_stdSimplex n y).toReal := by
    -- Rewrite the slice values at `0`, `1`, and `b` back to the simplex entropy terms.
    have hmidEntropy :
        Finset.sum s
          (fun i ↦ (((1 - b) * x i + b * y i) * Real.log ((1 - b) * x i + b * y i))) =
            (negative_entropy_on_stdSimplex n (a • x + b • y)).toReal := by
      calc
        Finset.sum s
            (fun i ↦ (((1 - b) * x i + b * y i) * Real.log ((1 - b) * x i + b * y i)))
            = ∑ i : Fin n, (((1 - b) * x i + b * y i) * Real.log ((1 - b) * x i + b * y i)) := by
                simpa [s] using segmentEntropySum_eq_fullEntropySum (n := n) hx hy b
        _ = (negative_entropy_on_stdSimplex n ((1 - b) • x + b • y)).toReal := by
              rw [negative_entropy_on_stdSimplex_toReal_of_mem
                ((convex_standardSimplex (𝕜 := ℝ) (ι := Fin n)) hx hy
                  (by linarith [hb]) hb (by ring))]
              simp [smul_eq_mul]
        _ = (negative_entropy_on_stdSimplex n (a • x + b • y)).toReal := by
              have hsegEq : ((1 - b) • x + b • y) = a • x + b • y := by
                funext i
                simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha']
              simp [hsegEq]
    have hxEntropy :
        Finset.sum s (fun i ↦ (x i * Real.log (x i))) =
          (negative_entropy_on_stdSimplex n x).toReal := by
      calc
        Finset.sum s (fun i ↦ (x i * Real.log (x i)))
            = ∑ i : Fin n, x i * Real.log (x i) := by
                simpa [s] using segmentEntropySum_eq_fullEntropySum (n := n) hx hy (0 : ℝ)
        _ = (negative_entropy_on_stdSimplex n x).toReal := by
              rw [negative_entropy_on_stdSimplex_toReal_of_mem hx]
    have hyEntropy :
        Finset.sum s (fun i ↦ (y i * Real.log (y i))) =
          (negative_entropy_on_stdSimplex n y).toReal := by
      calc
        Finset.sum s (fun i ↦ (y i * Real.log (y i)))
            = ∑ i : Fin n, y i * Real.log (y i) := by
                simpa [s] using segmentEntropySum_eq_fullEntropySum (n := n) hx hy (1 : ℝ)
        _ = (negative_entropy_on_stdSimplex n y).toReal := by
              rw [negative_entropy_on_stdSimplex_toReal_of_mem hy]
    have hphi'' : φ b ≤
        a * (negative_entropy_on_stdSimplex n x).toReal +
          b * (negative_entropy_on_stdSimplex n y).toReal := by
      simpa [φ, Lsq, s, hxEntropy, hyEntropy] using hphi
    simpa [φ, Lsq, s, hmidEntropy] using hphi''
  have hquad : (b * (1 - b) / 2) * Lsq = (a * b / 2) * Lsq := by
    rw [← ha']
    ring
  simpa [hquad] using hphi'

/-- Negative entropy on the standard simplex is strongly convex with modulus one for the canonical L1 norm. -/
theorem negative_entropy_on_stdSimplex_is_one_strongly_convex_l1 :
    StrongConvexOn
      (Set.preimage (WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) (standardSimplex ℝ (Fin n)))
      1
      (fun x : WithLp 1 (Fin n → ℝ) ↦
        (negative_entropy_on_stdSimplex n ((WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) x)).toReal) := by
  refine ⟨?_, ?_⟩
  · -- Convex combinations in `WithLp 1` stay in the simplex after forgetting the `ℓ₁` normed
    -- wrapper, exactly as in the Euclidean branch.
    intro x hx y hy a b ha hb hab
    change WithLp.ofLp (a • x + b • y) ∈ (standardSimplex ℝ (Fin n))
    simpa [WithLp.ofLp_add, WithLp.ofLp_smul] using
      ((convex_standardSimplex (𝕜 := ℝ) (ι := Fin n)) hx hy ha hb hab)
  · -- Consume the raw coordinate Jensen gap and rewrite the ambient `ℓ₁` norm only in the last
    -- line of the proof.
    intro x hx y hy a b ha hb hab
    have hraw :=
      entropyJensenGap_ge_l1Square
        (n := n) (x := WithLp.ofLp x) (y := WithLp.ofLp y) hx hy ha hb hab
    have hnorm :
        ‖x - y‖ ^ (2 : ℕ) = (∑ i : Fin n, |WithLp.ofLp (x - y) i|) ^ (2 : ℕ) := by
      rw [PiLp.norm_eq_of_L1]
      simp [Real.norm_eq_abs]
    have hraw' :
        (negative_entropy_on_stdSimplex n ((WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) (a • x + b • y))).toReal +
            (a * b / 2) * ‖x - y‖ ^ (2 : ℕ) ≤
          a * (negative_entropy_on_stdSimplex n ((WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) x)).toReal +
            b * (negative_entropy_on_stdSimplex n ((WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) y)).toReal := by
      rw [hnorm]
      simpa [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub] using hraw
    have hfinal :
        (negative_entropy_on_stdSimplex n (WithLp.ofLp (a • x + b • y))).toReal ≤
          a * (negative_entropy_on_stdSimplex n (WithLp.ofLp x)).toReal +
            b * (negative_entropy_on_stdSimplex n (WithLp.ofLp y)).toReal -
              a * b * ((1 : ℝ) / 2 * ‖x - y‖ ^ (2 : ℕ)) := by
      linarith
    simpa [smul_eq_mul] using hfinal

/-- Negative entropy on the standard simplex is strongly convex with modulus one for the canonical Euclidean norm. -/
theorem negative_entropy_on_stdSimplex_is_one_strongly_convex_l2 :
    StrongConvexOn
      (Set.preimage (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (standardSimplex ℝ (Fin n)))
      1
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        (negative_entropy_on_stdSimplex n ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) x)).toReal) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    change WithLp.ofLp (a • x + b • y) ∈ (standardSimplex ℝ (Fin n))
    simpa [WithLp.ofLp_add, WithLp.ofLp_smul] using
      ((convex_standardSimplex (𝕜 := ℝ) (ι := Fin n)) hx hy ha hb hab)
  · intro x hx y hy a b ha hb hab
    have hraw :=
      entropyJensenGap_ge_l2Square
        (n := n) (x := WithLp.ofLp x) (y := WithLp.ofLp y) hx hy ha hb hab
    have hnorm :
        ‖x - y‖ ^ (2 : ℕ) = ∑ i, (WithLp.ofLp (x - y) i) ^ (2 : ℕ) := by
      simpa using EuclideanSpace.real_norm_sq_eq (x - y)
    have hraw' :
        (negative_entropy_on_stdSimplex n ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (a • x + b • y))).toReal +
            (a * b / 2) * ‖x - y‖ ^ (2 : ℕ) ≤
          a * (negative_entropy_on_stdSimplex n ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) x)).toReal +
            b * (negative_entropy_on_stdSimplex n ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) y)).toReal := by
      rw [hnorm]
      simpa [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub] using hraw
    have hfinal :
        (negative_entropy_on_stdSimplex n (WithLp.ofLp (a • x + b • y))).toReal ≤
          a * (negative_entropy_on_stdSimplex n (WithLp.ofLp x)).toReal +
            b * (negative_entropy_on_stdSimplex n (WithLp.ofLp y)).toReal -
              a * b * ((1 : ℝ) / 2 * ‖x - y‖ ^ (2 : ℕ)) := by
      linarith
    simpa [smul_eq_mul] using hfinal

end

section

variable {n : ℕ}

/-- The scalar negative-entropy integrand `t ↦ t log t` on `[0, ∞)`, extended by `∞` on the
negative ray. -/
def negative_entropy_scalar : ℝ → EReal :=
  fun t ↦ if 0 ≤ t then ((t * Real.log t : ℝ) : EReal) else ⊤

/-- On the nonnegative ray, `negative_entropy_scalar` is the finite value `t log t`. -/
@[simp] theorem negative_entropy_scalar_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    negative_entropy_scalar t = ((t * Real.log t : ℝ) : EReal) := by
  simp [negative_entropy_scalar, ht]

/-- On the negative ray, `negative_entropy_scalar` takes the value `∞`. -/
@[simp] theorem negative_entropy_scalar_of_neg {t : ℝ} (ht : t < 0) :
    negative_entropy_scalar t = ⊤ := by
  simp [negative_entropy_scalar, not_le_of_gt ht]

/-- The sum of scalar negative entropies over Euclidean coordinates, extended by `∞`
outside the nonnegative orthant. -/
def negative_entropy_function (n : ℕ) : EuclideanSpace ℝ (Fin n) → EReal :=
  fun x ↦ ∑ i : Fin n, negative_entropy_scalar (x i)

/-- Evaluating `negative_entropy_function n` at `x` sums the scalar negative-entropy integrand over
the coordinates. -/
@[simp] theorem negative_entropy_function_apply (x : (EuclideanSpace ℝ (Fin n))) :
    negative_entropy_function n x = ∑ i, negative_entropy_scalar (x i) :=
  rfl

/-- Scalar negative entropy never takes the value `-∞` and is finite at `1`. -/
@[instance] lemma negativeEntropyScalar_isProper : IsProperExtendedRealFunction negative_entropy_scalar := by
  refine ⟨?_, ?_⟩
  · -- The scalar integrand only takes finite real values or `∞`, never `-∞`.
    intro t
    by_cases ht : 0 ≤ t
    · rw [negative_entropy_scalar_of_nonneg ht]
      simpa using (EReal.coe_ne_bot (t * Real.log t))
    · rw [negative_entropy_scalar_of_neg (lt_of_not_ge ht)]
      simp
  · -- The point `t = 1` lies in the effective domain and gives a finite value.
    refine ⟨1, ?_⟩
    rw [mem_effective_domain, negative_entropy_scalar_of_nonneg]
    · simp
    · norm_num

/-- The scalar entropy Fenchel objective is bounded above by `exp (s - 1)`
on the nonnegative ray. -/
lemma negativeEntropyObjective_le_expShift {s t : ℝ} (ht : 0 ≤ t) :
    s * t - t * Real.log t ≤ Real.exp (s - 1) := by
  by_cases hzero : t = 0
  · -- At the boundary point `t = 0`, the objective is `0`, so positivity of the exponential
    -- closes the estimate.
    subst hzero
    simpa using le_of_lt (Real.exp_pos (s - 1))
  · -- For `t > 0`, apply `log u ≤ u - 1` to `u = exp (s - 1) / t`.
    have ht_pos : 0 < t := lt_of_le_of_ne ht (by simpa [eq_comm] using hzero)
    have hquot_pos : 0 < Real.exp (s - 1) / t := by
      exact div_pos (Real.exp_pos (s - 1)) ht_pos
    have hlog := Real.log_le_sub_one_of_pos hquot_pos
    have hmul : t * Real.log (Real.exp (s - 1) / t) ≤ t * (Real.exp (s - 1) / t - 1) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_right hlog ht
    have hlog_div : Real.log (Real.exp (s - 1) / t) = (s - 1) - Real.log t := by
      rw [Real.log_div (Real.exp_ne_zero (s - 1)) hzero, Real.log_exp]
    have hbound : t * ((s - 1) - Real.log t) ≤ Real.exp (s - 1) - t := by
      calc
        t * ((s - 1) - Real.log t) = t * Real.log (Real.exp (s - 1) / t) := by
          rw [hlog_div]
        _ ≤ t * (Real.exp (s - 1) / t - 1) := hmul
        _ = Real.exp (s - 1) - t := by
          calc
            t * (Real.exp (s - 1) / t - 1) = t * (Real.exp (s - 1) / t) - t := by ring
            _ = Real.exp (s - 1) - t := by rw [mul_div_cancel₀ _ hzero]
    have hadd : t * ((s - 1) - Real.log t) + t ≤ Real.exp (s - 1) - t + t := by
      simpa [add_comm, add_left_comm, add_assoc] using add_le_add_right hbound t
    calc
      s * t - t * Real.log t = t * ((s - 1) - Real.log t) + t := by ring
      _ ≤ Real.exp (s - 1) - t + t := hadd
      _ = Real.exp (s - 1) := by ring

/-- The scalar entropy Fenchel objective attains `exp (s - 1)` at `t = exp (s - 1)`. -/
lemma negativeEntropyObjective_eq_expShift_atExp (s : ℝ) :
    s * Real.exp (s - 1) - Real.exp (s - 1) * Real.log (Real.exp (s - 1)) =
      Real.exp (s - 1) := by
  -- Evaluate the objective at the candidate optimizer and simplify with `log (exp z) = z`.
  rw [Real.log_exp]
  ring

/-- The extended-real scalar entropy Fenchel objective has greatest value `exp (s - 1)`. -/
lemma negativeEntropyScalarObjectiveEReal_isGreatest (s : ℝ) :
    IsGreatest
      (Set.range
        (fun t : ℝ ↦ ((((InnerProductSpace.toDualMap ℝ ℝ) s) t : ℝ) : EReal) -
          negative_entropy_scalar t))
      (((Real.exp (s - 1) : ℝ) : EReal)) := by
  refine ⟨?_, ?_⟩
  · -- The exponential point realizes the equality case from the scalar evaluation helper.
    refine ⟨Real.exp (s - 1), ?_⟩
    change
      ((((InnerProductSpace.toDualMap ℝ ℝ) s) (Real.exp (s - 1)) : ℝ) : EReal) -
        negative_entropy_scalar (Real.exp (s - 1)) =
          ((Real.exp (s - 1) : ℝ) : EReal)
    have hexp_nonneg : 0 ≤ Real.exp (s - 1) := le_of_lt (Real.exp_pos (s - 1))
    rw [negative_entropy_scalar_of_nonneg hexp_nonneg]
    rw [InnerProductSpace.toDualMap_apply_apply, Real.inner_apply, ← EReal.coe_sub]
    exact congrArg (fun t : ℝ ↦ (t : EReal))
      (negativeEntropyObjective_eq_expShift_atExp s)
  · -- Negative inputs give `⊥`, and nonnegative inputs are controlled by the real inequality.
    intro z hz
    rcases hz with ⟨t, rfl⟩
    change ((((InnerProductSpace.toDualMap ℝ ℝ) s) t : ℝ) : EReal) - negative_entropy_scalar t ≤
      ((Real.exp (s - 1) : ℝ) : EReal)
    by_cases ht : 0 ≤ t
    · rw [negative_entropy_scalar_of_nonneg ht]
      rw [InnerProductSpace.toDualMap_apply_apply, Real.inner_apply, ← EReal.coe_sub]
      exact_mod_cast negativeEntropyObjective_le_expShift (s := s) ht
    · rw [negative_entropy_scalar_of_neg (lt_of_not_ge ht), EReal.sub_top]
      simp

/-- The primal Fenchel conjugate of scalar negative entropy is `s ↦ exp (s - 1)`. -/
theorem negative_entropy_scalar_conjugate_eq (s : ℝ) :
    (conjugate_function_primal negative_entropy_scalar) s = ((Real.exp (s - 1) : ℝ) : EReal) := by
  -- Rewrite the primal conjugate as the `EReal` supremum of the scalar Fenchel objective.
  rw [conjugate_function_primal_apply, conjugate_function_apply]
  -- The scalar optimization helper identifies that supremum with its greatest value.
  exact (negativeEntropyScalarObjectiveEReal_isGreatest s).csSup_eq

/-- The primal Fenchel conjugate of coordinatewise negative entropy on Euclidean space
is the sum of the scalar conjugates. -/
theorem negative_entropy_function_conjugate_eq_sum_scalar_conjugates
    (y : (EuclideanSpace ℝ (Fin n))) :
    (conjugate_function_primal (negative_entropy_function n)) y = ∑ i, (conjugate_function_primal negative_entropy_scalar) (y i) :=
  by
  rw [conjugate_function_primal_apply]
  -- Package the Euclidean pairing as a coordinate dual on `EuclideanSpace ℝ (Fin n)`.
  let coordinateDual : Module.Dual ℝ (EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun x ↦ dotProduct y.ofLp x.ofLp
      map_add' := by
        intro x z
        simp [dotProduct_add]
      map_smul' := by
        intro a x
        simp [dotProduct_smul] }
  have hdual : ((InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin n))) y : Module.Dual ℝ (EuclideanSpace ℝ (Fin n))) = coordinateDual := by
    ext x
    suffices hinner : inner ℝ y x = y.ofLp ⬝ᵥ x.ofLp by
      simpa [coordinateDual, InnerProductSpace.toDualMap_apply_apply] using hinner
    calc
      inner ℝ y x = x.ofLp ⬝ᵥ y.ofLp := by
        simpa using (EuclideanSpace.inner_eq_star_dotProduct (x := y) (y := x))
      _ = y.ofLp ⬝ᵥ x.ofLp := dotProduct_comm _ _
  rw [hdual]
  have hcoord :
      conjugate_function (negative_entropy_function n) coordinateDual =
        conjugate_function (fun x : Fin n → ℝ ↦ ∑ i, negative_entropy_scalar (x i))
          (dotProductEquiv ℝ (Fin n) y.ofLp) := by
    -- Unfold both conjugates and transport the attainable-value range through `ofLp`/`toLp`.
    rw [conjugate_function_apply, conjugate_function_apply]
    let primalObj : (EuclideanSpace ℝ (Fin n)) → EReal :=
      fun x ↦ (coordinateDual x : EReal) - negative_entropy_function n x
    let coordObj : (Fin n → ℝ) → EReal :=
      fun x ↦ (((dotProductEquiv ℝ (Fin n) y.ofLp) x : ℝ) : EReal) -
        ∑ i, negative_entropy_scalar (x i)
    have hprimal_coord : ∀ x : (EuclideanSpace ℝ (Fin n)), primalObj x = coordObj x.ofLp := by
      intro x
      simp [primalObj, coordObj, coordinateDual, negative_entropy_function, dotProductEquiv]
    have hcoord_primal : ∀ x : Fin n → ℝ, primalObj (WithLp.toLp 2 x) = coordObj x := by
      intro x
      simpa [WithLp.ofLp_toLp] using hprimal_coord (WithLp.toLp 2 x)
    have hrange : Set.range primalObj = Set.range coordObj := by
      ext r
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.ofLp, hprimal_coord x⟩
      · rintro ⟨x, rfl⟩
        exact ⟨WithLp.toLp 2 x, hcoord_primal x⟩
    rw [hrange]
  have hsep :=
    conjugate_function_separable_sum_eq_sum_conjugate_function
      (f := fun _ : Fin n ↦ negative_entropy_scalar)
      (h_proper := fun _ : Fin n ↦ negativeEntropyScalar_isProper)
      (y := fun i : Fin n ↦ LinearMap.toSpanSingleton ℝ ℝ (y i))
  rw [lsum_toSpanSingleton_eq_dotProductEquiv] at hsep
  -- The coordinate-side separable-sum theorem now applies directly.
  calc
    conjugate_function (negative_entropy_function n) coordinateDual
        = conjugate_function (fun x : Fin n → ℝ ↦ ∑ i, negative_entropy_scalar (x i))
            (dotProductEquiv ℝ (Fin n) y.ofLp) := hcoord
    _ =
        ∑ i, conjugate_function negative_entropy_scalar
          (LinearMap.toSpanSingleton ℝ ℝ (y i)) := hsep
    _ = ∑ i, (conjugate_function_primal negative_entropy_scalar) (y i) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [conjugate_function_primal_apply]
      congr 1

/-- The primal Fenchel conjugate of coordinatewise negative entropy on Euclidean space
is the sum of `exp (y i - 1)` over the coordinates. -/
theorem negative_entropy_function_conjugate_eq_sum_exp
    (y : (EuclideanSpace ℝ (Fin n))) :
    (conjugate_function_primal (negative_entropy_function n)) y = ∑ i, ((Real.exp (y i - 1) : ℝ) : EReal) := by
  -- Replace each scalar conjugate term by the scalar exponential formula.
  rw [negative_entropy_function_conjugate_eq_sum_scalar_conjugates]
  -- The remaining finite sum simplifies coordinatewise by the scalar conjugate theorem.
  simp [negative_entropy_scalar_conjugate_eq]

end
