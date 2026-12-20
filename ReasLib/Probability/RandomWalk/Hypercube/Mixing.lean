/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.RandomWalk.Hypercube
public import ReasLib.Probability.Kernel.MeasureComp
public import ReasLib.MeasureTheory.Measure.TotalVariation
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Invariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixing of the lazy hypercube walk

The Walsh basis diagonalizes the transition operator on the hypercube. In positive
dimension and with holding probability strictly between zero and one, the largest
nonconstant eigenvalue modulus is strictly less than one. Its `n`-th power bounds
the deviation of each `n`-step singleton probability from its uniform value.

Summing the singleton bounds gives exponential convergence in total variation from
any initial law. The same bound implies uniqueness of the invariant distribution.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 18.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory

noncomputable section

namespace ProbabilityTheory.Hypercube

section LazyHypercube

variable (N : ℕ) [NeZero N] (ε : Set.Ioo (0 : ℝ) 1)

/-- For positive dimension, this rate is the modulus of the largest nontrivial eigenvalue
of the lazy hypercube walk. -/
@[expose] def lazyConvergenceFactor : ℝ :=
  max (|1 - 2 * (1 - (ε : ℝ)) / N|) (|2 * (ε : ℝ) - 1|)

/-- The Walsh character indexed by the coordinate set `S`. -/
private def hypercubeWalshChar (S : Finset (Fin N)) : Vertex N → ℝ :=
  fun x ↦ S.prod fun i ↦ if x i then (-1 : ℝ) else 1

/-- Flipping a Boolean sign changes the corresponding Walsh factor by
`-1`. -/
private theorem hypercubeWalshCoord_flip (b : Bool) :
    (if !b then (-1 : ℝ) else 1) = (-1 : ℝ) * (if b then (-1 : ℝ) else 1) := by
  -- Proof comment: check the two Boolean values directly.
  cases b <;> norm_num

/-- Flipping coordinate `i` multiplies the Walsh character by `-1`
exactly when `i ∈ S`. -/
private theorem hypercubeWalshChar_flipAt (S : Finset (Fin N))
    (x : Vertex N) (i : Fin N) :
    hypercubeWalshChar (N := N) S (flipAt x i) =
      (if i ∈ S then (-1 : ℝ) else 1) * hypercubeWalshChar (N := N) S x := by
  by_cases hi : i ∈ S
  · -- Proof comment: isolate the flipped coordinate with `insert_erase`; its factor changes by
    -- `-1`, while every remaining factor is unchanged.
    rw [← Finset.insert_erase hi, hypercubeWalshChar, hypercubeWalshChar, Finset.prod_insert,
      Finset.prod_insert]
    · have hprod :
        (S.erase i).prod (fun j ↦ if flipAt x i j then (-1 : ℝ) else 1) =
          (S.erase i).prod (fun j ↦ if x j then (-1 : ℝ) else 1) := by
        refine Finset.prod_congr rfl ?_
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [flipAt, Function.update_of_ne hji]
      have hflipi :
          (if flipAt x i i then (-1 : ℝ) else 1) =
            (-1 : ℝ) * (if x i then (-1 : ℝ) else 1) := by
        simpa [flipAt] using hypercubeWalshCoord_flip (x i)
      rw [hprod, hflipi]
      simp [hi, mul_assoc]
    · exact Finset.notMem_erase _ _
    · exact Finset.notMem_erase _ _
  · -- Proof comment: when `i ∉ S`, every factor of the Walsh product is untouched by the update.
    rw [hypercubeWalshChar, hypercubeWalshChar]
    have hprod :
        S.prod (fun j ↦ if flipAt x i j then (-1 : ℝ) else 1) =
          S.prod (fun j ↦ if x j then (-1 : ℝ) else 1) := by
      refine Finset.prod_congr rfl ?_
      intro j hj
      have hji : j ≠ i := by
        intro hji
        exact hi (hji ▸ hj)
      simp [flipAt, Function.update_of_ne hji]
    rw [hprod]
    simp [hi]

/-- Summing the Walsh character over all one-coordinate flips yields
the expected affine factor `(N - 2 * |S|)`. -/
private theorem sum_hypercubeWalshChar_flipAt (S : Finset (Fin N))
    (x : Vertex N) :
    ∑ i : Fin N, hypercubeWalshChar (N := N) S (flipAt x i) =
      ((N : ℝ) - 2 * S.card) * hypercubeWalshChar (N := N) S x := by
  have hindicator :
      ∑ i : Fin N, (if i ∈ S then (1 : ℝ) else 0) = S.card := by
    -- Proof comment: the indicator of `S` sums to the number of coordinates contained in `S`.
    simpa [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_ite_mem (s := Finset.univ) (t := S) (f := fun _ : Fin N ↦ (1 : ℝ)))
  have hcoeff :
      ∑ i : Fin N, (if i ∈ S then (-1 : ℝ) else 1) = (N : ℝ) - 2 * S.card := by
    -- Proof comment: rewrite each sign as `1 - 2 * 1_S(i)` and sum the indicator.
    calc
      ∑ i : Fin N, (if i ∈ S then (-1 : ℝ) else 1)
        = ∑ i : Fin N, (1 - 2 * (if i ∈ S then (1 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            by_cases his : i ∈ S <;> norm_num [his]
      _ = (∑ i : Fin N, (1 : ℝ)) - 2 * ∑ i : Fin N, (if i ∈ S then (1 : ℝ) else 0) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (N : ℝ) - 2 * S.card := by
            rw [hindicator]
            simp [Finset.sum_const, nsmul_eq_mul]
  -- Proof comment: factor out the common value `χ_S x` after rewriting each flipped character.
  calc
    ∑ i : Fin N, hypercubeWalshChar (N := N) S (flipAt x i)
      = ∑ i : Fin N, (if i ∈ S then (-1 : ℝ) else 1) * hypercubeWalshChar (N := N) S x := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [hypercubeWalshChar_flipAt (N := N) (S := S) x i]
    _ = (∑ i : Fin N, (if i ∈ S then (-1 : ℝ) else 1)) *
          hypercubeWalshChar (N := N) S x := by
          rw [Finset.sum_mul]
    _ = ((N : ℝ) - 2 * S.card) * hypercubeWalshChar (N := N) S x := by
          rw [hcoeff]

/-- Every Walsh character is an eigenfunction of the lazy hypercube
kernel with eigenvalue `1 - 2 * (1 - ε) * |S| / N`. -/
private theorem hypercubeWalshChar_eigenvalue (S : Finset (Fin N))
    (x : Vertex N) :
    ∫ y, hypercubeWalshChar (N := N) S y ∂ lazyKernel N ε x =
      (1 - 2 * (1 - (ε : ℝ)) * S.card / N) * hypercubeWalshChar (N := N) S x := by
  let χ : ℝ := hypercubeWalshChar (N := N) S x
  -- Proof comment: the one-step action formula reduces the eigenvalue computation to the finite
  -- Walsh flip sum, which was already collapsed to `(N - 2 * |S|) χ_S(x)`.
  calc
    ∫ y, hypercubeWalshChar (N := N) S y ∂ lazyKernel N ε x
      = (ε : ℝ) * hypercubeWalshChar (N := N) S x +
          ((1 - (ε : ℝ)) / N) *
            ∑ i : Fin N, hypercubeWalshChar (N := N) S (flipAt x i) := by
          rw [integral_lazyKernel (N := N) (ε := ε)
            (f := hypercubeWalshChar (N := N) S) x]
    _ = (ε : ℝ) * χ + ((1 - (ε : ℝ)) / N) * (((N : ℝ) - 2 * S.card) * χ) := by
          rw [sum_hypercubeWalshChar_flipAt (N := N) (S := S) x]
    _ = (1 - 2 * (1 - (ε : ℝ)) * S.card / N) * χ := by
          have hN0 : (N : ℝ) ≠ 0 := by
            exact_mod_cast (NeZero.ne N)
          field_simp [hN0]
          ring_nf
    _ = (1 - 2 * (1 - (ε : ℝ)) * S.card / N) * hypercubeWalshChar (N := N) S x := by
          simp [χ]

/-- Every Walsh character has absolute value `1`. -/
private theorem hypercubeWalshChar_abs_eq_one (S : Finset (Fin N))
    (x : Vertex N) :
    |hypercubeWalshChar (N := N) S x| = 1 := by
  -- Proof comment: each Walsh factor is either `1` or `-1`, so the finite product also has
  -- absolute value `1`.
  induction S using Finset.induction_on with
  | empty =>
      simp [hypercubeWalshChar]
  | insert i T hi hT =>
      have hT' : |∏ j ∈ T, if x j then (-1 : ℝ) else 1| = 1 := by
        simpa [hypercubeWalshChar] using hT
      rw [hypercubeWalshChar, Finset.prod_insert, abs_mul, hT']
      · cases hxi : x i <;> simp [hxi]
      · exact hi

/-- Adjoining a fresh coordinate factors the Walsh character by the
corresponding sign at that coordinate. -/
private theorem hypercubeWalshChar_insert {S : Finset (Fin N)} {i : Fin N}
    (hi : i ∉ S) (x : Vertex N) :
    hypercubeWalshChar (N := N) (insert i S) x =
      (if x i then (-1 : ℝ) else 1) * hypercubeWalshChar (N := N) S x := by
  -- Proof comment: isolate the fresh coordinate with `Finset.prod_insert`.
  rw [hypercubeWalshChar, Finset.prod_insert, hypercubeWalshChar]
  exact hi

/-- Opposite Boolean values contribute a sign `-1` in the Walsh
product. -/
private theorem hypercubeWalshCoord_mul_of_ne {b c : Bool} (hbc : b ≠ c) :
    (if b then (-1 : ℝ) else 1) * (if c then (-1 : ℝ) else 1) = -1 := by
  -- Proof comment: check the two possible unequal Boolean pairs directly.
  cases b <;> cases c <;> simp at hbc ⊢

/-- Summing `χ_S x χ_S y` over all coordinate subsets gives the Walsh
kernel `|E|` on the diagonal and `0` off the diagonal. -/
private theorem hypercubeWalshKernel_overPowerset (x y : Vertex N) :
    ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
      hypercubeWalshChar (N := N) S x * hypercubeWalshChar (N := N) S y =
        if x = y then Fintype.card (Vertex N) else 0 := by
  classical
  by_cases hxy : x = y
  · subst hxy
    -- Proof comment: on the diagonal every summand is `1`, so only the number of subsets
    -- remains.
    calc
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
          hypercubeWalshChar (N := N) S x * hypercubeWalshChar (N := N) S x =
          ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset, (1 : ℝ) := by
            refine Finset.sum_congr rfl ?_
            intro S hS
            have hχ : hypercubeWalshChar (N := N) S x * hypercubeWalshChar (N := N) S x = 1 := by
              have habs := hypercubeWalshChar_abs_eq_one (N := N) S x
              have hsq : hypercubeWalshChar (N := N) S x ^ 2 = 1 := by
                nlinarith [sq_abs (hypercubeWalshChar (N := N) S x), habs]
              simpa [pow_two] using hsq
            simpa using hχ
      _ = Fintype.card (((Finset.univ : Finset (Fin N)).powerset : Finset (Finset (Fin N)))) := by
            simp
      _ = Fintype.card (Vertex N) := by
            simp [Vertex]
      _ = if x = x then Fintype.card (Vertex N) else 0 := by simp
  · -- Proof comment: choose a differing coordinate and pair each subset with the subset obtained
    -- by toggling that coordinate; the two paired terms cancel.
    have hcoord : ∃ i : Fin N, x i ≠ y i := by
      by_contra hcoord
      apply hxy
      ext i
      by_contra hi
      exact hcoord ⟨i, hi⟩
    rcases hcoord with ⟨i, hi⟩
    let term : Finset (Fin N) → ℝ := fun S ↦
      hypercubeWalshChar (N := N) S x * hypercubeWalshChar (N := N) S y
    have hpair :
        ∀ S ∈ (Finset.univ.erase i).powerset, term (insert i S) = -term S := by
      intro S hS
      have hiS : i ∉ S := by
        exact Finset.notMem_of_mem_powerset_of_notMem hS
          (Finset.notMem_erase i (Finset.univ : Finset (Fin N)))
      have hx :
          hypercubeWalshChar (N := N) (insert i S) x =
            (if x i then (-1 : ℝ) else 1) * hypercubeWalshChar (N := N) S x :=
        hypercubeWalshChar_insert (N := N) hiS x
      have hy :
          hypercubeWalshChar (N := N) (insert i S) y =
            (if y i then (-1 : ℝ) else 1) * hypercubeWalshChar (N := N) S y :=
        hypercubeWalshChar_insert (N := N) hiS y
      have hsign :
          (if x i then (-1 : ℝ) else 1) * (if y i then (-1 : ℝ) else 1) = -1 :=
        hypercubeWalshCoord_mul_of_ne hi
      calc
        term (insert i S)
          = ((if x i then (-1 : ℝ) else 1) * hypercubeWalshChar (N := N) S x) *
              ((if y i then (-1 : ℝ) else 1) * hypercubeWalshChar (N := N) S y) := by
                simp [term, hx, hy]
        _ = ((if x i then (-1 : ℝ) else 1) * (if y i then (-1 : ℝ) else 1)) * term S := by
              ring
        _ = -term S := by simp [term, hsign]
    calc
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset, term S
        = ∑ S ∈ (Finset.univ.erase i).powerset, term S +
            ∑ S ∈ (Finset.univ.erase i).powerset, term (insert i S) := by
              have hins : insert i (Finset.univ.erase i) = (Finset.univ : Finset (Fin N)) :=
                Finset.insert_erase (Finset.mem_univ i)
              simpa only [hins] using
                (Finset.sum_powerset_insert
                  (s := Finset.univ.erase i) (a := i) (Finset.notMem_erase _ _) term)
      _ = ∑ S ∈ (Finset.univ.erase i).powerset, term S +
            ∑ S ∈ (Finset.univ.erase i).powerset, (-term S) := by
              refine congrArg ((∑ S ∈ (Finset.univ.erase i).powerset, term S) + ·) ?_
              refine Finset.sum_congr rfl ?_
              intro S hS
              exact hpair S hS
      _ = 0 := by
            simpa using add_neg_cancel (∑ S ∈ (Finset.univ.erase i).powerset, term S)
      _ = if x = y then Fintype.card (Vertex N) else 0 := by simp [hxy]

/-- The Walsh eigenvalue relation iterates over all kernel powers. -/
private theorem hypercubeWalshChar_iterate_eigenvalue (S : Finset (Fin N))
    (x : Vertex N) :
    ∀ n : ℕ,
      ∫ y, hypercubeWalshChar (N := N) S y ∂((lazyKernel N ε) ^ n) x =
        (1 - 2 * (1 - (ε : ℝ)) * S.card / N) ^ n * hypercubeWalshChar (N := N) S x := by
  intro n
  induction n with
  | zero =>
      -- Proof comment: the zero-step kernel is the Dirac mass at the starting state.
      rw [pow_zero]
      change ∫ y, hypercubeWalshChar (N := N) S y ∂(Kernel.id x) =
        (1 - 2 * (1 - (ε : ℝ)) * S.card / N) ^ 0 * hypercubeWalshChar (N := N) S x
      simpa [Kernel.id_apply] using
        (MeasureTheory.integral_dirac (f := hypercubeWalshChar (N := N) S) (a := x))
  | succ n ih =>
      rw [pow_succ']
      change (∫ y, hypercubeWalshChar (N := N) S y
        ∂(lazyKernel N ε ∘ₖ (lazyKernel N ε ^ n)) x) = _
      have hInt :
          Integrable (hypercubeWalshChar (N := N) S)
            ((lazyKernel N ε ∘ₖ (lazyKernel N ε ^ n)) x) :=
        Integrable.of_finite
      -- Proof comment: rewrite the kernel power into the exact composition spelling expected by
      -- `Kernel.integral_comp`, then use the one-step eigenvalue inside the outer integral.
      rw [Kernel.integral_comp (a := x) (κ := lazyKernel N ε ^ n) (η := lazyKernel N ε) hInt]
      calc
        ∫ z, ∫ y, hypercubeWalshChar (N := N) S y ∂(lazyKernel N ε) z ∂((lazyKernel N ε) ^ n) x
          = ∫ z,
              (1 - 2 * (1 - (ε : ℝ)) * S.card / N) * hypercubeWalshChar (N := N) S z
                ∂((lazyKernel N ε) ^ n) x := by
                  refine integral_congr_ae ?_
                  exact Filter.Eventually.of_forall fun z ↦
                    hypercubeWalshChar_eigenvalue (N := N) (ε := ε) S z
        _ = (1 - 2 * (1 - (ε : ℝ)) * S.card / N) *
              ∫ z, hypercubeWalshChar (N := N) S z ∂((lazyKernel N ε) ^ n) x := by
                rw [integral_const_mul]
        _ = (1 - 2 * (1 - (ε : ℝ)) * S.card / N) *
              ((1 - 2 * (1 - (ε : ℝ)) * S.card / N) ^ n *
                hypercubeWalshChar (N := N) S x) := by
                rw [ih]
        _ = (1 - 2 * (1 - (ε : ℝ)) * S.card / N) ^ (n + 1) *
              hypercubeWalshChar (N := N) S x := by
                ring_nf

/-- Every nontrivial Walsh eigenvalue is bounded by the explicit
convergence factor. -/
private theorem hypercubeWalshEigenvalue_abs_le_convergenceFactor
    (S : Finset (Fin N)) (hS : S.Nonempty) :
    |1 - 2 * (1 - (ε : ℝ)) * S.card / N| ≤ lazyConvergenceFactor N ε := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hcard_pos : 0 < S.card := Finset.card_pos.mpr hS
  have hcard_le : S.card ≤ N := by
    simpa using (Finset.card_le_univ S)
  by_cases hN : N = 1
  · -- Proof comment: in dimension `1`, the only nonempty Walsh mode is the top mode.
    have hcard : S.card = 1 := by omega
    subst hN
    have hendpoints : (1 : ℝ) - 2 * (1 - (ε : ℝ)) = 2 * (ε : ℝ) - 1 := by ring
    simpa [lazyConvergenceFactor, hcard, hendpoints]
  · have hNgt : 1 < N := by omega
    let a : ℝ := 1 - 2 * (1 - (ε : ℝ)) / N
    let b : ℝ := 2 * (ε : ℝ) - 1
    let α : ℝ := ((N : ℝ) - S.card) / ((N : ℝ) - 1)
    let β : ℝ := ((S.card : ℝ) - 1) / ((N : ℝ) - 1)
    have hden_pos : 0 < (N : ℝ) - 1 := by
      have hNgt' : (1 : ℝ) < N := by exact_mod_cast hNgt
      linarith
    have hα_nonneg : 0 ≤ α := by
      refine div_nonneg ?_ hden_pos.le
      exact sub_nonneg.mpr (by exact_mod_cast hcard_le)
    have hβ_nonneg : 0 ≤ β := by
      refine div_nonneg ?_ hden_pos.le
      have hcard_one_le : (1 : ℝ) ≤ S.card := by
        exact_mod_cast Nat.succ_le_of_lt hcard_pos
      linarith
    have hαβ : α + β = 1 := by
      unfold α β
      field_simp [show ((N : ℝ) - 1) ≠ 0 by linarith]
      ring
    have hlin :
        1 - 2 * (1 - (ε : ℝ)) * S.card / N = α * a + β * b := by
      unfold α β a b
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
      have hNm1 : (N : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hN0, hNm1]
      ring
    calc
      |1 - 2 * (1 - (ε : ℝ)) * S.card / N| = |α * a + β * b| := by rw [hlin]
      _ ≤ |α * a| + |β * b| := by simpa using abs_add_le (α * a) (β * b)
      _ = α * |a| + β * |b| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hα_nonneg, abs_of_nonneg hβ_nonneg]
      _ ≤ α * max |a| |b| + β * max |a| |b| := by
            gcongr
            exact le_max_left _ _
            exact le_max_right _ _
      _ = lazyConvergenceFactor N ε := by
            rw [show α * max |a| |b| + β * max |a| |b| = (α + β) * max |a| |b| by ring]
            simp [hαβ, lazyConvergenceFactor, a, b]

/-- Integrating one Walsh summand against the `n`-step law applies
the iterated eigenvalue to the starting state and leaves the terminal Walsh factor untouched. -/
private theorem hypercubeLazyKernel_walshSummand_integral_eq
    (n : ℕ) (x y : Vertex N) (S : Finset (Fin N)) :
    ∫ z, hypercubeWalshChar (N := N) S z * hypercubeWalshChar (N := N) S y
        ∂((lazyKernel N ε ^ n) x) =
      (1 - 2 * (1 - (ε : ℝ)) * S.card / N) ^ n *
        hypercubeWalshChar (N := N) S x * hypercubeWalshChar (N := N) S y := by
  -- Proof comment: pull the terminal Walsh factor outside the integral, then use the iterated
  -- Walsh eigenvalue relation for the remaining integral.
  calc
    ∫ z, hypercubeWalshChar (N := N) S z * hypercubeWalshChar (N := N) S y
        ∂((lazyKernel N ε ^ n) x)
      = (∫ z, hypercubeWalshChar (N := N) S z ∂((lazyKernel N ε ^ n) x)) *
          hypercubeWalshChar (N := N) S y := by
            simpa [mul_comm, mul_left_comm, mul_assoc] using
              (integral_const_mul (r := hypercubeWalshChar (N := N) S y)
                (f := fun z : Vertex N ↦ hypercubeWalshChar (N := N) S z))
    _ = ((1 - 2 * (1 - (ε : ℝ)) * S.card / N) ^ n * hypercubeWalshChar (N := N) S x) *
          hypercubeWalshChar (N := N) S y := by
            rw [hypercubeWalshChar_iterate_eigenvalue (N := N) (ε := ε) S x n]
    _ = (1 - 2 * (1 - (ε : ℝ)) * S.card / N) ^ n *
          hypercubeWalshChar (N := N) S x * hypercubeWalshChar (N := N) S y := by
            ring

/-- The `n`-step singleton mass admits the explicit Walsh expansion
with the eigenvalue powers of the lazy hypercube walk. -/
private theorem hypercubeLazyKernel_singletonReal_eq_walshSum
    (n : ℕ) (x y : Vertex N) :
    (Fintype.card (Vertex N) : ℝ) * (((lazyKernel N ε ^ n) x).real {y}) =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
        (1 - 2 * (1 - (ε : ℝ)) * S.card / N) ^ n *
          hypercubeWalshChar (N := N) S x * hypercubeWalshChar (N := N) S y := by
  calc
    (Fintype.card (Vertex N) : ℝ) * (((lazyKernel N ε ^ n) x).real {y})
      = (Fintype.card (Vertex N) : ℝ) *
          ∫ z, (if z = y then (1 : ℝ) else 0) ∂((lazyKernel N ε ^ n) x) := by
            have hindicator :
                (fun z : Vertex N ↦ if z = y then (1 : ℝ) else 0) =
                  ({y} : Set (Vertex N)).indicator (1 : Vertex N → ℝ) := by
              funext z
              simp [Set.indicator_apply]
            rw [hindicator]
            congr 1
            exact (integral_indicator_one (μ := (lazyKernel N ε ^ n) x)
              (measurableSet_singleton y)).symm
    _ = ∫ z, (Fintype.card (Vertex N) : ℝ) * (if z = y then (1 : ℝ) else 0)
          ∂((lazyKernel N ε ^ n) x) := by
            rw [integral_const_mul]
    _ = ∫ z,
          ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
            hypercubeWalshChar (N := N) S z * hypercubeWalshChar (N := N) S y
          ∂((lazyKernel N ε ^ n) x) := by
            refine integral_congr_ae ?_
            exact Filter.Eventually.of_forall fun z ↦ by
              by_cases hzy : z = y
              · simpa [hzy] using
                  (hypercubeWalshKernel_overPowerset (N := N) z y).symm
              · simpa [hzy] using
                  (hypercubeWalshKernel_overPowerset (N := N) z y).symm
    _ = ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
          ∫ z, hypercubeWalshChar (N := N) S z * hypercubeWalshChar (N := N) S y
            ∂((lazyKernel N ε ^ n) x) := by
            rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    _ = ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
          (1 - 2 * (1 - (ε : ℝ)) * S.card / N) ^ n *
            hypercubeWalshChar (N := N) S x * hypercubeWalshChar (N := N) S y := by
            refine Finset.sum_congr rfl ?_
            intro S hS
            rw [hypercubeLazyKernel_walshSummand_integral_eq (N := N) (ε := ε) n x y S]

/-- The uniform hypercube law has real singleton mass `|E|⁻¹`. -/
private theorem hypercubeUniformDistribution_real_apply_singleton (x : Vertex N) :
    (uniformDistribution N : Measure (Vertex N)).real {x} =
      (Fintype.card (Vertex N) : ℝ)⁻¹ := by
  rw [measureReal_def, uniformDistribution_apply_singleton (N := N) x]
  simp

/-- The Walsh summand occurring in the singleton-mass expansion of
the lazy hypercube walk. -/
private def hypercubeWalshSingletonSummand
    (n : ℕ) (x y : Vertex N) (S : Finset (Fin N)) : ℝ :=
  (1 - 2 * (1 - (ε : ℝ)) * S.card / N) ^ n *
    hypercubeWalshChar (N := N) S x * hypercubeWalshChar (N := N) S y

/-- After removing the empty Walsh mode, the scaled singleton
deviation is exactly the sum over the nonempty coordinate subsets. -/
private theorem hypercubeLazyKernel_singletonDeviation_scaled_eq_nonemptyWalshSum
    (n : ℕ) (x y : Vertex N) :
    (Fintype.card (Vertex N) : ℝ) *
        ((((lazyKernel N ε ^ n) x).real {y}) -
          (uniformDistribution N : Measure (Vertex N)).real {y}) =
      ∑ S ∈ ((Finset.univ : Finset (Fin N)).powerset).filter Finset.Nonempty,
        hypercubeWalshSingletonSummand (N := N) (ε := ε) n x y S := by
  have hcard_ne : (Fintype.card (Vertex N) : ℝ) ≠ 0 := by
    positivity
  have hsum_split :
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
          hypercubeWalshSingletonSummand (N := N) (ε := ε) n x y S =
        ∑ S ∈ ((Finset.univ : Finset (Fin N)).powerset).filter Finset.Nonempty,
            hypercubeWalshSingletonSummand (N := N) (ε := ε) n x y S +
          ∑ S ∈ ((Finset.univ : Finset (Fin N)).powerset).filter (fun S ↦ ¬ S.Nonempty),
            hypercubeWalshSingletonSummand (N := N) (ε := ε) n x y S := by
    simpa using
      (Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset (Fin N)).powerset)
        (p := Finset.Nonempty)
        (f := hypercubeWalshSingletonSummand (N := N) (ε := ε) n x y)).symm
  have hempty :
      ∑ S ∈ ((Finset.univ : Finset (Fin N)).powerset).filter (fun S ↦ ¬ S.Nonempty),
          hypercubeWalshSingletonSummand (N := N) (ε := ε) n x y S = 1 := by
    have hemptySet :
        ((Finset.univ : Finset (Fin N)).powerset).filter (fun S ↦ ¬ S.Nonempty) = {∅} := by
      ext S
      simp [Finset.not_nonempty_iff_eq_empty]
    rw [hemptySet]
    simp [hypercubeWalshSingletonSummand, hypercubeWalshChar]
  -- Proof comment: the Walsh expansion contains one constant empty-mode contribution `1`; after
  -- subtracting the uniform singleton mass, only the nonempty modes remain.
  calc
    (Fintype.card (Vertex N) : ℝ) *
        ((((lazyKernel N ε ^ n) x).real {y}) -
          (uniformDistribution N : Measure (Vertex N)).real {y})
      = (Fintype.card (Vertex N) : ℝ) * (((lazyKernel N ε ^ n) x).real {y}) - 1 := by
          rw [hypercubeUniformDistribution_real_apply_singleton (N := N) y]
          field_simp [hcard_ne]
    _ = (∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
          hypercubeWalshSingletonSummand (N := N) (ε := ε) n x y S) - 1 := by
          rw [hypercubeLazyKernel_singletonReal_eq_walshSum N ε n x y]
          rfl
    _ =
        ∑ S ∈ ((Finset.univ : Finset (Fin N)).powerset).filter Finset.Nonempty,
          hypercubeWalshSingletonSummand (N := N) (ε := ε) n x y S := by
          rw [hsum_split, hempty]
          ring

/-- The sum of the nonempty Walsh modes is bounded by the cardinality
of the hypercube times the explicit convergence factor. -/
private theorem hypercubeWalshSingletonSummand_nonempty_sum_bound
    (n : ℕ) (x y : Vertex N) :
    |∑ S ∈ ((Finset.univ : Finset (Fin N)).powerset).filter Finset.Nonempty,
        hypercubeWalshSingletonSummand (N := N) (ε := ε) n x y S|
      ≤ (Fintype.card (Vertex N) : ℝ) *
          lazyConvergenceFactor N ε ^ n := by
  have hrate_nonneg : 0 ≤ lazyConvergenceFactor N ε := by
    exact le_trans (abs_nonneg _) (le_max_left _ _)
  calc
    |∑ S ∈ ((Finset.univ : Finset (Fin N)).powerset).filter Finset.Nonempty,
        hypercubeWalshSingletonSummand (N := N) (ε := ε) n x y S|
      ≤ ∑ S ∈ ((Finset.univ : Finset (Fin N)).powerset).filter Finset.Nonempty,
          |hypercubeWalshSingletonSummand (N := N) (ε := ε) n x y S| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ ((Finset.univ : Finset (Fin N)).powerset).filter Finset.Nonempty,
          lazyConvergenceFactor N ε ^ n := by
          refine Finset.sum_le_sum ?_
          intro S hS
          rw [hypercubeWalshSingletonSummand, abs_mul, abs_mul,
            hypercubeWalshChar_abs_eq_one (N := N) S x,
            hypercubeWalshChar_abs_eq_one (N := N) S y, mul_one, mul_one, abs_pow]
          have hnonempty : S.Nonempty := (Finset.mem_filter.mp hS).2
          exact pow_le_pow_left₀ (abs_nonneg _)
            (hypercubeWalshEigenvalue_abs_le_convergenceFactor
              (N := N) (ε := ε) S hnonempty) _
    _ = (((Finset.univ : Finset (Fin N)).powerset.filter Finset.Nonempty).card : ℝ) *
          lazyConvergenceFactor N ε ^ n := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
    _ ≤ (Fintype.card (Vertex N) : ℝ) *
          lazyConvergenceFactor N ε ^ n := by
          have hcard_le :
              (((Finset.univ : Finset (Fin N)).powerset.filter Finset.Nonempty).card : ℝ) ≤
                (Fintype.card (Vertex N) : ℝ) := by
            calc
              (((Finset.univ : Finset (Fin N)).powerset.filter Finset.Nonempty).card : ℝ)
                  ≤ (((Finset.univ : Finset (Fin N)).powerset).card : ℝ) := by
                    exact_mod_cast
                      (Finset.card_filter_le
                        ((Finset.univ : Finset (Fin N)).powerset) Finset.Nonempty)
              _ = (Fintype.card (Vertex N) : ℝ) := by
                    simp [Vertex]
          have hpownonneg : 0 ≤ lazyConvergenceFactor N ε ^ n := by
            exact pow_nonneg hrate_nonneg _
          nlinarith

/-- Scaling by the hypercube cardinality converts the singleton
deviation bound into the same scaled convergence-factor bound. -/
private theorem hypercubeLazyKernel_singletonDeviation_scaled_bound
    (n : ℕ) (x y : Vertex N) :
    (Fintype.card (Vertex N) : ℝ) *
        |((lazyKernel N ε ^ n) x).real {y} -
          (uniformDistribution N : Measure (Vertex N)).real {y}|
      ≤ (Fintype.card (Vertex N) : ℝ) *
          lazyConvergenceFactor N ε ^ n := by
  have hcard_pos : 0 < (Fintype.card (Vertex N) : ℝ) := by
    positivity
  have habs :
      (Fintype.card (Vertex N) : ℝ) *
          |((lazyKernel N ε ^ n) x).real {y} -
            (uniformDistribution N : Measure (Vertex N)).real {y}| =
        |(Fintype.card (Vertex N) : ℝ) *
          (((lazyKernel N ε ^ n) x).real {y} -
            (uniformDistribution N : Measure (Vertex N)).real {y})| := by
    rw [abs_mul, abs_of_nonneg hcard_pos.le]
  -- Proof comment: the previous identity rewrites the scaled deviation as a nonempty Walsh sum,
  -- and the Walsh-mode bound controls that sum.
  rw [habs, hypercubeLazyKernel_singletonDeviation_scaled_eq_nonemptyWalshSum (N := N) (ε := ε) n x y]
  simpa [abs_of_nonneg hcard_pos.le] using
    hypercubeWalshSingletonSummand_nonempty_sum_bound (N := N) (ε := ε) n x y

/-- From a fixed starting state, every singleton mass differs from the
uniform singleton mass by at most `lazyConvergenceFactor N ε ^ n`. -/
theorem lazyKernel_singleton_uniformBound
    (n : ℕ) (x y : Vertex N) :
    |(((lazyKernel N ε ^ n) x).real {y} -
        (uniformDistribution N : Measure (Vertex N)).real {y})|
      ≤ lazyConvergenceFactor N ε ^ n := by
  have hcard_pos : 0 < (Fintype.card (Vertex N) : ℝ) := by
    positivity
  have hscaled :=
    hypercubeLazyKernel_singletonDeviation_scaled_bound (N := N) (ε := ε) n x y
  -- Proof comment: divide the scaled estimate by the positive hypercube cardinality.
  nlinarith

/-- Averaging the Dirac-start singleton bound over the initial law
preserves the same bound for the evolved law. -/
private theorem hypercubeLazyKernel_compMeasure_singleton_uniformBound
    (μ : ProbabilityMeasure (Vertex N)) (n : ℕ) (y : Vertex N) :
    |((((lazyKernel N ε ^ n) ∘ₘ (μ : Measure (Vertex N))).real {y}) -
        (uniformDistribution N : Measure (Vertex N)).real {y})|
      ≤ lazyConvergenceFactor N ε ^ n := by
  exact MeasureTheory.Measure.comp_singletonGap_le_of_rowBound (lazyKernel N ε ^ n) μ
    (uniformDistribution N) (lazyConvergenceFactor N ε ^ n)
      (lazyKernel_singleton_uniformBound N ε n) y

-- Proof sketch: diagonalize the walk by the Walsh basis on `{0,1}^N`, use the resulting explicit
-- singleton-mass expansion to bound every point mass by the largest nontrivial Walsh eigenvalue,
-- and then translate that finite-state pointwise estimate into total variation.
/-- The lazy hypercube walk converges exponentially fast to the uniform
distribution in total variation, with rate given by the largest nontrivial eigenvalue modulus. -/
theorem lazyKernel_totalVariation_exponential_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ μ : ProbabilityMeasure (Vertex N),
      totalVariationDistance (Kernel.compProbabilityMeasure (lazyKernel N ε ^ n) μ)
        (uniformDistribution N) ≤ C * lazyConvergenceFactor N ε ^ n := by
  refine ⟨(Fintype.card (Vertex N) : ℝ) / 2, by positivity, ?_⟩
  intro n μ
  let νn := Kernel.compProbabilityMeasure (lazyKernel N ε ^ n) μ
  have hsingletons :
      ∀ y : Vertex N,
        |(((νn : ProbabilityMeasure (Vertex N)) : Measure (Vertex N)).real {y} -
            (uniformDistribution N : Measure (Vertex N)).real {y})|
          ≤ lazyConvergenceFactor N ε ^ n := by
    intro y
    simpa only [νn, Kernel.compProbabilityMeasure_toMeasure] using
      hypercubeLazyKernel_compMeasure_singleton_uniformBound (N := N) (ε := ε) μ n y
  have htv :
      totalVariationDistance
          νn
          (uniformDistribution N)
        ≤ (Fintype.card (Vertex N) : ℝ) *
            (lazyConvergenceFactor N ε ^ n) / 2 :=
    ProbabilityTheory.totalVariationDistance_le_of_singletonGap νn (uniformDistribution N)
      (lazyConvergenceFactor N ε ^ n) hsingletons
  calc
    totalVariationDistance
        νn
        (uniformDistribution N)
      ≤ (Fintype.card (Vertex N) : ℝ) *
          (lazyConvergenceFactor N ε ^ n) / 2 := htv
    _ = ((Fintype.card (Vertex N) : ℝ) / 2) *
          lazyConvergenceFactor N ε ^ n := by
          ring

/-- The explicit hypercube convergence factor is strictly less than
`1`. -/
theorem lazyConvergenceFactor_lt_one :
    lazyConvergenceFactor N ε < 1 := by
  have hε0 : 0 < (ε : ℝ) := ε.2.1
  have hε1 : (ε : ℝ) < 1 := ε.2.2
  have hNpos : 0 < (N : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hNge1 : (1 : ℝ) ≤ N := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne N))
  have hsub_nonneg : 0 ≤ 1 - (ε : ℝ) := by
    linarith
  have hdiv_pos : 0 < (1 - (ε : ℝ)) / N := by
    exact div_pos (sub_pos.mpr hε1) hNpos
  have hdiv_lt_one : (1 - (ε : ℝ)) / N < 1 := by
    have hdiv_le_sub : (1 - (ε : ℝ)) / N ≤ 1 - (ε : ℝ) := by
      calc
        (1 - (ε : ℝ)) / N = (1 - (ε : ℝ)) * ((1 : ℝ) / N) := by ring
        _ ≤ (1 - (ε : ℝ)) * 1 := by
              gcongr
              have hone_div_le : (1 : ℝ) / N ≤ 1 := by
                have hNne : (N : ℝ) ≠ 0 := by positivity
                field_simp [hNne]
                linarith
              exact hone_div_le
        _ = 1 - (ε : ℝ) := by ring
    have hsub_lt_one : 1 - (ε : ℝ) < 1 := by
      linarith
    exact lt_of_le_of_lt hdiv_le_sub hsub_lt_one
  have hfirst : |1 - 2 * (1 - (ε : ℝ)) / N| < 1 := by
    let a : ℝ := (1 - (ε : ℝ)) / N
    have hN0 : (N : ℝ) ≠ 0 := by
      exact_mod_cast (NeZero.ne N)
    have hfirst_eq : 1 - 2 * (1 - (ε : ℝ)) / N = 1 - 2 * a := by
      unfold a
      field_simp [hN0]
    have ha_pos : 0 < a := hdiv_pos
    have ha_lt_one : a < 1 := hdiv_lt_one
    have hleft : -1 < 1 - 2 * a := by
      nlinarith
    have hright : 1 - 2 * a < 1 := by
      nlinarith
    rw [hfirst_eq]
    exact abs_lt.mpr ⟨hleft, hright⟩
  have hsecond : |2 * (ε : ℝ) - 1| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  exact max_lt hfirst hsecond

-- Proof sketch: invariance forces every `n`-step law started from `μ` to remain equal to `μ`.
-- The singleton-mass convergence bound then shows every singleton mass of `μ` matches the
-- corresponding uniform singleton mass, hence the measures are equal on the finite hypercube.
/-- Any invariant distribution of the lazy hypercube walk is the uniform distribution. -/
theorem lazyKernel_invariantDistribution_eq_uniform
    (μ : ProbabilityMeasure (Vertex N))
    (hμ : Kernel.Invariant (lazyKernel N ε) (μ : Measure (Vertex N))) :
    μ = uniformDistribution N := by
  let κ : Kernel (Vertex N) (Vertex N) := lazyKernel N ε
  have hrate_lt : lazyConvergenceFactor N ε < 1 :=
    lazyConvergenceFactor_lt_one (N := N) (ε := ε)
  have hpowInvariant :
      ∀ n : ℕ, Kernel.Invariant (κ ^ n) (μ : Measure (Vertex N)) := by
    intro n
    induction n with
    | zero =>
        rw [pow_zero]
        change Kernel.id ∘ₘ (μ : Measure (Vertex N)) = (μ : Measure (Vertex N))
        exact Measure.id_comp
    | succ n ih =>
        rw [pow_succ']
        change Kernel.Invariant (κ ∘ₖ (κ ^ n)) (μ : Measure (Vertex N))
        exact Kernel.Invariant.comp hμ ih
  have hsingletonReal :
      ∀ y : Vertex N,
        (μ : Measure (Vertex N)).real {y} =
          (uniformDistribution N : Measure (Vertex N)).real {y} := by
    intro y
    by_contra hy
    have hdiff_pos :
        0 <
          |((μ : Measure (Vertex N)).real {y} -
              (uniformDistribution N : Measure (Vertex N)).real {y})| := by
      exact abs_pos.mpr (sub_ne_zero.mpr hy)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hdiff_pos hrate_lt
    have hbound :=
      hypercubeLazyKernel_compMeasure_singleton_uniformBound
        (N := N) (ε := ε) μ n y
    have hpowEq :
        (κ ^ n) ∘ₘ (μ : Measure (Vertex N)) = (μ : Measure (Vertex N)) := by
      simpa [Kernel.Invariant] using hpowInvariant n
    rw [hpowEq] at hbound
    exact (not_lt_of_ge hbound) hn
  apply ProbabilityMeasure.toMeasure_injective
  refine Measure.ext_of_singleton fun y ↦ ?_
  have hreal := hsingletonReal y
  rw [measureReal_def, measureReal_def] at hreal
  exact
    (ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top (μ : Measure (Vertex N)) {y})
      (measure_ne_top (uniformDistribution N : Measure (Vertex N)) {y})).mp hreal

end LazyHypercube

end ProbabilityTheory.Hypercube
