/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Data.Real.Archimedean
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Fin.Basic
public import Mathlib.Tactic.FinCases

/-!
# One-variable interval partitions and Darboux sums

Finite strictly increasing partitions of closed real intervals and their lower and upper
Darboux sums, together with the bound relating endpoint bounds `m` and `M` to the lower
and upper sums.
-/

open scoped BigOperators

/-- A finite strictly increasing partition of the closed interval `[a, b]`: a finite list
`x₀, x₁, …, xₙ` of points with `x₀ = a` and `xₙ = b`. -/
public structure IntervalPartition (a b : ℝ) where
  n : ℕ
  points : Fin (n + 1) → ℝ
  mono : StrictMono points
  left_eq : points 0 = a
  right_eq : points ⟨n, Nat.lt_succ_self _⟩ = b

variable {a b : ℝ}

/-- The mesh length `Δxᵢ = xᵢ - xᵢ₋₁` for the `i`-th subinterval. -/
@[expose] public def IntervalPartition.delta (P : IntervalPartition a b) (i : Fin P.n) : ℝ :=
  P.points i.succ - P.points (Fin.castSucc i)

/-- The infimum of `f` on the `i`-th closed subinterval. -/
@[expose] public noncomputable def lowerTag (f : ℝ → ℝ) (P : IntervalPartition a b) (i : Fin P.n) :
    ℝ :=
  sInf (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ))

/-- The supremum of `f` on the `i`-th closed subinterval. -/
@[expose] public noncomputable def upperTag (f : ℝ → ℝ) (P : IntervalPartition a b) (i : Fin P.n) :
    ℝ :=
  sSup (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ))

/-- Lower Darboux sum `L(P, f) = ∑ mᵢ Δxᵢ`. -/
@[expose] public noncomputable def lowerDarbouxSum (f : ℝ → ℝ) (P : IntervalPartition a b) : ℝ :=
  ∑ i : Fin P.n, lowerTag f P i * P.delta i

/-- Upper Darboux sum `U(P, f) = ∑ Mᵢ Δxᵢ`. -/
@[expose] public noncomputable def upperDarbouxSum (f : ℝ → ℝ) (P : IntervalPartition a b) : ℝ :=
  ∑ i : Fin P.n, upperTag f P i * P.delta i

/-- If `f : ℝ → ℝ` is bounded between `m` and `M` on the closed interval `[a, b]`, then every
partition `P` of `[a, b]` satisfies `m * (b - a) ≤ L(P, f) ≤ U(P, f) ≤ M * (b - a)`. -/
public lemma lower_upper_sum_bounds {f : ℝ → ℝ} {a b m M : ℝ}
    (hmin : ∀ x ∈ Set.Icc a b, m ≤ f x) (hmax : ∀ x ∈ Set.Icc a b, f x ≤ M)
    (P : IntervalPartition a b) :
    m * (b - a) ≤ lowerDarbouxSum f P ∧
      lowerDarbouxSum f P ≤ upperDarbouxSum f P ∧
      upperDarbouxSum f P ≤ M * (b - a) := by
  classical
  have sum_succ_sub_castSucc : ∀ {n : ℕ} (g : Fin (n + 1) → ℝ),
      (∑ i : Fin n, (g i.succ - g (Fin.castSucc i))) = g (Fin.last n) - g 0 := by
    intro n g
    induction n with
    | zero =>
        simp
    | succ n ih =>
        have hsum :=
          (Fin.sum_univ_succ (f := fun i : Fin (n + 1) => (g i.succ - g (Fin.castSucc i))))
        have hih : (∑ i : Fin n, (g (i.succ).succ - g (Fin.castSucc (i.succ)))) =
            g (Fin.last (n + 1)) - g 1 := by
          simpa using (ih (g := fun j : Fin (n + 1) => g j.succ))
        calc
          (∑ i : Fin (n + 1), (g i.succ - g (Fin.castSucc i)))
              = (g (Fin.succ 0) - g (Fin.castSucc 0)) +
                  ∑ i : Fin n, (g (i.succ).succ - g (Fin.castSucc (i.succ))) := hsum
          _ = (g (Fin.succ 0) - g (Fin.castSucc 0)) + (g (Fin.last (n + 1)) - g 1) := by
                rw [hih]
          _ = (g 1 - g 0) + (g (Fin.last (n + 1)) - g 1) := by
                simp
          _ = g (Fin.last (n + 1)) - g 0 := by ring
  have hdelta_nonneg (i : Fin P.n) : 0 ≤ P.delta i := by
    refine sub_nonneg.mpr ?_
    exact le_of_lt (P.mono (Fin.castSucc_lt_succ (i := i)))
  have hsum_delta : (∑ i : Fin P.n, P.delta i) = b - a := by
    have h := sum_succ_sub_castSucc (g := P.points)
    simpa [IntervalPartition.delta, P.left_eq, P.right_eq, Fin.last] using h
  have hsub (i : Fin P.n) :
      Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ) ⊆ Set.Icc a b := by
    intro x hx
    rcases hx with ⟨hx1, hx2⟩
    have hmono : Monotone P.points := P.mono.monotone
    have hleft : a ≤ P.points (Fin.castSucc i) := by
      have h0 : P.points 0 ≤ P.points (Fin.castSucc i) := hmono (Fin.zero_le _)
      simpa [P.left_eq] using h0
    have hright : P.points i.succ ≤ b := by
      have hlast : P.points i.succ ≤ P.points (Fin.last P.n) := hmono (Fin.le_last _)
      simpa [P.right_eq, Fin.last] using hlast
    exact ⟨le_trans hleft hx1, le_trans hx2 hright⟩
  have htag_bounds (i : Fin P.n) :
      m ≤ lowerTag f P i ∧ lowerTag f P i ≤ upperTag f P i ∧ upperTag f P i ≤ M := by
    have hleft_le : P.points (Fin.castSucc i) ≤ P.points i.succ :=
      le_of_lt (P.mono (Fin.castSucc_lt_succ (i := i)))
    have hxIcc : P.points (Fin.castSucc i) ∈
        Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ) := by
      exact ⟨le_rfl, hleft_le⟩
    have hnonempty : (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)).Nonempty := by
      refine ⟨f (P.points (Fin.castSucc i)), ?_⟩
      exact ⟨P.points (Fin.castSucc i), hxIcc, rfl⟩
    have hbelow : BddBelow (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)) := by
      refine ⟨m, ?_⟩
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact hmin x (hsub i hx)
    have habove : BddAbove (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)) := by
      refine ⟨M, ?_⟩
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact hmax x (hsub i hx)
    have hmin_i : m ≤ lowerTag f P i := by
      refine le_csInf hnonempty ?_
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact hmin x (hsub i hx)
    have hmax_i : upperTag f P i ≤ M := by
      refine csSup_le hnonempty ?_
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact hmax x (hsub i hx)
    have hminmax : lowerTag f P i ≤ upperTag f P i := by
      have hlow : lowerTag f P i ≤ f (P.points (Fin.castSucc i)) := by
        refine csInf_le hbelow ?_
        exact ⟨P.points (Fin.castSucc i), hxIcc, rfl⟩
      have hupp : f (P.points (Fin.castSucc i)) ≤ upperTag f P i := by
        refine le_csSup habove ?_
        exact ⟨P.points (Fin.castSucc i), hxIcc, rfl⟩
      exact le_trans hlow hupp
    exact ⟨hmin_i, ⟨hminmax, hmax_i⟩⟩
  have hminsum : ∑ i : Fin P.n, m * P.delta i ≤ lowerDarbouxSum f P := by
    simpa [lowerDarbouxSum] using
      (Finset.sum_le_sum (by
        intro i hi
        exact mul_le_mul_of_nonneg_right (htag_bounds i).1 (hdelta_nonneg i)))
  have hmid : lowerDarbouxSum f P ≤ upperDarbouxSum f P := by
    simpa [lowerDarbouxSum, upperDarbouxSum] using
      (Finset.sum_le_sum (by
        intro i hi
        exact mul_le_mul_of_nonneg_right (htag_bounds i).2.1 (hdelta_nonneg i)))
  have hmaxsum : upperDarbouxSum f P ≤ ∑ i : Fin P.n, M * P.delta i := by
    simpa [upperDarbouxSum] using
      (Finset.sum_le_sum (by
        intro i hi
        exact mul_le_mul_of_nonneg_right (htag_bounds i).2.2 (hdelta_nonneg i)))
  have hmin : m * (b - a) ≤ lowerDarbouxSum f P := by
    calc
      m * (b - a) = m * (∑ i : Fin P.n, P.delta i) := by
        simp [hsum_delta]
      _ = ∑ i : Fin P.n, m * P.delta i := by
        simpa using
          (Finset.mul_sum (s := (Finset.univ : Finset (Fin P.n))) (f := fun i => P.delta i) m)
      _ ≤ lowerDarbouxSum f P := hminsum
  have hmax : upperDarbouxSum f P ≤ M * (b - a) := by
    calc
      upperDarbouxSum f P ≤ ∑ i : Fin P.n, M * P.delta i := hmaxsum
      _ = M * (∑ i : Fin P.n, P.delta i) := by
        simpa using
          (Finset.mul_sum (s := (Finset.univ : Finset (Fin P.n))) (f := fun i => P.delta i) M).symm
      _ = M * (b - a) := by
        simp [hsum_delta]
  exact ⟨hmin, hmid, hmax⟩

/-- For `a < b < c`, the three-point partition of `[a, c]` with points `a, b, c` contains `b`. -/
public lemma intervalPartition_three_points {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∃ P : IntervalPartition a c, b ∈ Set.range P.points := by
  classical
  let P : IntervalPartition a c :=
    { n := 2
      points := ![a, b, c]
      mono := by
        refine (Fin.strictMono_iff_lt_succ (f := ![a, b, c])).2 ?_
        intro i
        fin_cases i <;> simp [hab, hbc]
      left_eq := by simp
      right_eq := by simp }
  refine ⟨P, ?_⟩
  refine ⟨1, by simp [P]⟩
