/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.PNat.Defs
public import Mathlib.Basic.Real.Basic
public import ReasLib.Analysis.FunctionSymmetry.CoordinatePermutation
public import ReasLib.Analysis.Sequence.Cesaro
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic.FieldSimp

/-!
# Averaging over coordinate permutations

`exchangeableAverage` averages a real-valued functional over all permutations
of the first `n` coordinates of a sequence. Reindexing the sum shows that the
result is invariant under those permutations.

For a positive prefix length, each coordinate occurs equally often in the
first position. Averaging evaluation at that position therefore gives the
arithmetic mean of the prefix, or the Cesàro prefix average for a sequence
of real-valued functions evaluated at a common point.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 12.
-/

@[expose] public section

universe u

variable {E : Type u}

/-- The averaged permutation symmetrization of a real-valued functional on sequence space over the
first `n` coordinates. -/
noncomputable def exchangeableAverage (n : ℕ) (φ : (ℕ → E) → ℝ) : (ℕ → E) → ℝ :=
  fun x ↦ (∑ ρ : Equiv.Perm (Fin n), φ (permutePrefix n ρ x)) / Nat.factorial n

/-- Each fiber of the evaluation at `i : Fin n` on `Equiv.Perm (Fin n)` has
cardinality `(n - 1)!`. -/
theorem Equiv.Perm.card_apply_fiber_fin {n : ℕ} (i j : Fin n) :
    Fintype.card {ρ : Equiv.Perm (Fin n) // ρ i = j} = Nat.factorial (n - 1) := by
  classical
  let c : ℕ := Fintype.card {ρ : Equiv.Perm (Fin n) // ρ i = i}
  have hconst :
      ∀ j : Fin n, Fintype.card {ρ : Equiv.Perm (Fin n) // ρ i = j} = c := by
    intro j
    -- Every fiber is equivalent to the fiber over `i`.
    dsimp [c]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun ρ ↦ ?_
        invFun := fun ρ ↦ ?_
        left_inv := ?_
        right_inv := ?_ }
    · -- Swapping `j` with `i` sends the `j`-fiber to the `i`-fiber.
      refine ⟨Equiv.swap j i * ρ.1, ?_⟩
      simp [Equiv.Perm.mul_apply, ρ.2]
    · -- The same swap is an involution, so it also gives the inverse map.
      refine ⟨Equiv.swap j i * ρ.1, ?_⟩
      simp [Equiv.Perm.mul_apply, ρ.2]
    · intro ρ
      ext k
      -- Cancelling the swap on the left recovers the original permutation.
      simp
    · intro ρ
      ext k
      -- The same involutive cancellation proves the right inverse identity.
      simp
  have hcard :
      Nat.factorial n = n * c := by
    -- Partition the permutation set by the value of `ρ i` and replace each fiber by the common
    -- cardinal `c`.
    have hMapsTo :
        ((Finset.univ : Finset (Equiv.Perm (Fin n))) :
          Set (Equiv.Perm (Fin n))).MapsTo
          (fun ρ : Equiv.Perm (Fin n) ↦ ρ i) (Finset.univ : Finset (Fin n)) :=
      fun _ _ ↦ Finset.mem_univ _
    calc
      Nat.factorial n =
          ∑ j : Fin n,
            (Finset.filter (fun ρ : Equiv.Perm (Fin n) ↦ ρ i = j)
              (Finset.univ : Finset (Equiv.Perm (Fin n)))).card := by
            simpa [Fintype.card_perm] using
              (Finset.card_eq_sum_card_fiberwise hMapsTo)
      _ = ∑ j : Fin n, Fintype.card {ρ : Equiv.Perm (Fin n) // ρ i = j} := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            simpa using
              (Fintype.card_subtype (fun ρ : Equiv.Perm (Fin n) ↦ ρ i = j)).symm
      _ = ∑ j : Fin n, c := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            exact hconst j
      _ = n * c := by
            simp [c]
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hfiber : c = Nat.factorial (n - 1) := by
    -- Compare the partition count with `n * (n - 1)! = n!`.
    apply Nat.mul_left_cancel hn
    calc
      n * c = Nat.factorial n := hcard.symm
      _ = n * Nat.factorial (n - 1) := by
            exact (Nat.mul_factorial_pred (Nat.ne_of_gt hn)).symm
  exact (hconst j).trans hfiber

/-- Summing `x (ρ 0)` over all finite permutations counts each of the
first `n` coordinates exactly `(n - 1)!` times. -/
private theorem sum_perm_apply_zero_eq_factorialPred_mul_sum (n : ℕ+) (x : ℕ → ℝ) :
    (∑ ρ : Equiv.Perm (Fin (n : ℕ)), x (ρ 0)) =
      (Nat.factorial ((n : ℕ) - 1) : ℝ) * ∑ i : Fin (n : ℕ), x i := by
  classical
  -- Rewrite the sum by grouping permutations according to the value of `ρ 0`.
  have hMapsTo :
      ((Finset.univ : Finset (Equiv.Perm (Fin (n : ℕ)))) :
        Set (Equiv.Perm (Fin (n : ℕ)))).MapsTo
        (fun ρ : Equiv.Perm (Fin (n : ℕ)) ↦ ρ 0) (Finset.univ : Finset (Fin (n : ℕ))) :=
    fun _ _ ↦ Finset.mem_univ _
  calc
    (∑ ρ : Equiv.Perm (Fin (n : ℕ)), x (ρ 0)) =
        ∑ i : Fin (n : ℕ),
          ∑ ρ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (n : ℕ)))) with ρ 0 = i, x i := by
            symm
            exact Finset.sum_fiberwise_of_maps_to' hMapsTo fun i : Fin (n : ℕ) ↦ x i
    _ = ∑ i : Fin (n : ℕ),
          ((Fintype.card {ρ : Equiv.Perm (Fin (n : ℕ)) // ρ 0 = i} : ℝ) * x i) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            -- Each inner fiber sum is a constant repeated `#fiber` times.
            have hcard :
                ((Finset.filter (fun ρ : Equiv.Perm (Fin (n : ℕ)) ↦ ρ 0 = i)
                  (Finset.univ : Finset (Equiv.Perm (Fin (n : ℕ))))).card : ℝ) =
                  Fintype.card {ρ : Equiv.Perm (Fin (n : ℕ)) // ρ 0 = i} := by
              exact_mod_cast
                (Fintype.card_subtype (fun ρ : Equiv.Perm (Fin (n : ℕ)) ↦ ρ 0 = i)).symm
            calc
              ∑ ρ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (n : ℕ)))) with ρ 0 = i, x i =
                  ((Finset.filter (fun ρ : Equiv.Perm (Fin (n : ℕ)) ↦ ρ 0 = i)
                    (Finset.univ : Finset (Equiv.Perm (Fin (n : ℕ))))).card : ℝ) * x i := by
                    rw [Finset.sum_const, nsmul_eq_mul]
              _ = (Fintype.card {ρ : Equiv.Perm (Fin (n : ℕ)) // ρ 0 = i} : ℝ) * x i := by
                    rw [hcard]
    _ = ∑ i : Fin (n : ℕ), (Nat.factorial ((n : ℕ) - 1) : ℝ) * x i := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [Equiv.Perm.card_apply_fiber_fin (0 : Fin (n : ℕ)) i]
    _ = (Nat.factorial ((n : ℕ) - 1) : ℝ) * ∑ i : Fin (n : ℕ), x i := by
          rw [← Finset.mul_sum]

-- Proof sketch: in the orbit of the first coordinate under the permutation action of `S(n)`,
-- each of the first `n` coordinates appears equally often, so averaging the evaluation map
-- `x ↦ x 0` over all permutations yields the empirical mean of the first `n` coordinates.
/-- The permutation average of the first-coordinate functional is the empirical mean of the
first `n` coordinates. -/
theorem exchangeableAverage_apply_zero (n : ℕ+) :
    exchangeableAverage (n : ℕ) (fun x ↦ x 0) =
      fun x ↦ (∑ i : Fin (n : ℕ), x i) / (n : ℝ) := by
  funext x
  have hsum := sum_perm_apply_zero_eq_factorialPred_mul_sum n x
  have hprefix :
      (∑ ρ : Equiv.Perm (Fin (n : ℕ)), permutePrefix (n : ℕ) ρ x 0) =
        ∑ ρ : Equiv.Perm (Fin (n : ℕ)), x (ρ 0) := by
    refine Finset.sum_congr rfl ?_
    intro ρ hρ
    exact permutePrefix_eval_fin ρ x 0
  have hn_ne_zero : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt n.pos)
  have hfactorial_ne_zero : (Nat.factorial ((n : ℕ) - 1) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero ((n : ℕ) - 1)
  have hfactorial :
      (Nat.factorial (n : ℕ) : ℝ) = (n : ℝ) * Nat.factorial ((n : ℕ) - 1) := by
    exact_mod_cast (Nat.mul_factorial_pred (Nat.ne_of_gt n.pos)).symm
  -- Substitute the fiberwise count and cancel the common factorial factor.
  calc
    exchangeableAverage (n : ℕ) (fun y ↦ y 0) x =
        ((Nat.factorial ((n : ℕ) - 1) : ℝ) * ∑ i : Fin (n : ℕ), x i) /
          Nat.factorial (n : ℕ) := by
            rw [exchangeableAverage, hprefix, hsum]
    _ = ((Nat.factorial ((n : ℕ) - 1) : ℝ) * ∑ i : Fin (n : ℕ), x i) /
          ((n : ℝ) * Nat.factorial ((n : ℕ) - 1)) := by
            rw [hfactorial]
    _ = (∑ i : Fin (n : ℕ), x i) / (n : ℝ) := by
          field_simp [hn_ne_zero, hfactorial_ne_zero]

/-- Pulling back the permutation average of the first-coordinate functional along the
sample-sequence map gives the zero-based Cesàro average of the first `n + 1` coordinates. -/
theorem exchangeableAverage_zero_comp_swap_eq_prefixAverage
    {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) :
    exchangeableAverage (n + 1) (fun x ↦ x 0) ∘ Function.swap X = Cesaro.prefixAverage X n := by
  funext ω
  have h := congrArg (fun f ↦ f (Function.swap X ω))
    (exchangeableAverage_apply_zero ⟨n + 1, Nat.succ_pos n⟩)
  calc
    (exchangeableAverage (n + 1) (fun x ↦ x 0) ∘ Function.swap X) ω =
        (∑ i : Fin (n + 1), X i ω) / ((n + 1 : ℕ) : ℝ) := h
    _ = Cesaro.prefixAverage X n ω := by
      rw [Cesaro.prefixAverage_def, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ X i ω),
        div_eq_mul_inv, mul_comm]

-- Proof sketch: composing the permutation average with another permutation of the first `n`
-- coordinates just reindexes the finite sum over `Equiv.Perm (Fin n)`.
/-- The permutation average `exchangeableAverage n φ` is `n`-symmetric. -/
theorem exchangeableAverage_isNSymmetric {E : Type u} (n : ℕ) (φ : (ℕ → E) → ℝ) :
    IsNSymmetricSequenceMap n (exchangeableAverage n φ) := by
  intro ρ x
  -- Rewrite the inner permutation composition as multiplication in `Equiv.Perm (Fin n)`.
  have hsumRewrite :
      ∀ τ : Equiv.Perm (Fin n),
        φ (permutePrefix n τ (permutePrefix n ρ x)) =
          φ (permutePrefix n (ρ * τ) x) := by
    intro τ
    simpa using congrArg φ (permutePrefix_comp_apply τ ρ x)
  have hsumPrefix :
      (∑ τ : Equiv.Perm (Fin n), φ (permutePrefix n τ (permutePrefix n ρ x)) : ℝ) =
        ∑ τ : Equiv.Perm (Fin n), φ (permutePrefix n (ρ * τ) x) := by
    let F : Equiv.Perm (Fin n) → ℝ := fun τ ↦ φ (permutePrefix n τ (permutePrefix n ρ x))
    let G : Equiv.Perm (Fin n) → ℝ := fun τ ↦ φ (permutePrefix n (ρ * τ) x)
    have hFG : F = G := by
      funext τ
      exact hsumRewrite τ
    simpa [F, G] using congrArg (fun H : Equiv.Perm (Fin n) → ℝ ↦ ∑ τ, H τ) hFG
  have hsumReindex :
      (∑ τ : Equiv.Perm (Fin n), φ (permutePrefix n τ (permutePrefix n ρ x)) : ℝ) =
        ∑ τ : Equiv.Perm (Fin n), φ (permutePrefix n τ x) := by
    calc
      (∑ τ : Equiv.Perm (Fin n), φ (permutePrefix n τ (permutePrefix n ρ x)) : ℝ) =
          ∑ τ : Equiv.Perm (Fin n), φ (permutePrefix n (ρ * τ) x) := hsumPrefix
      _ = ∑ τ : Equiv.Perm (Fin n), φ (permutePrefix n τ x) := by
            -- Reindex the finite sum by left multiplication with `ρ`.
            simpa using
              (Function.Bijective.sum_comp (Group.mulLeft_bijective ρ)
                (fun τ : Equiv.Perm (Fin n) ↦ φ (permutePrefix n τ x)))
  simp [exchangeableAverage, hsumReindex]

/-- The average over permutations of the first `n` coordinates of a real-valued functional of the
first `k` coordinates is `n`-symmetric for arbitrary `n` and `k`. -/
theorem symmetrizedAverage_isNSymmetric (n k : ℕ) (φ : (Fin k → E) → ℝ) :
    IsNSymmetricSequenceMap n (exchangeableAverage n (fun x ↦ φ (fun i ↦ x i))) :=
  exchangeableAverage_isNSymmetric n (fun x ↦ φ (fun i ↦ x i))
