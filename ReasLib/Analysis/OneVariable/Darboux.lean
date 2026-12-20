/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Tactic.Cases
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Sort

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Pointwise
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
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import ReasLib.Topology.Compact.RealValued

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

/-- Each closed subinterval of a partition lies in the ambient closed interval. -/
public lemma IntervalPartition.subinterval_subset {a b : ℝ} (P : IntervalPartition a b) (i : Fin P.n) :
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

/-- A pointwise upper bound on the ambient interval bounds each upper tag from above. -/
public lemma upperTag_le_of_forall_le {a b : ℝ} {h : ℝ → ℝ} {M : ℝ}
    (P : IntervalPartition a b) (i : Fin P.n)
    (hmax : ∀ x ∈ Set.Icc a b, h x ≤ M) :
    upperTag h P i ≤ M := by
  refine csSup_le ?_ ?_
  · refine ⟨h (P.points (Fin.castSucc i)), ?_⟩
    refine ⟨P.points (Fin.castSucc i), ?_, rfl⟩
    exact ⟨le_rfl, le_of_lt (P.mono (Fin.castSucc_lt_succ (i := i)))⟩
  · intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hxIcc : x ∈ Set.Icc a b := IntervalPartition.subinterval_subset P i hx
    exact hmax x hxIcc

/-- If `-M` bounds the function from below on the ambient interval, then it bounds each
lower tag from below. -/
public lemma neg_le_lowerTag {a b : ℝ} {h : ℝ → ℝ} {M : ℝ}
    (P : IntervalPartition a b) (i : Fin P.n)
    (hmin : ∀ x ∈ Set.Icc a b, -M ≤ h x) :
    -M ≤ lowerTag h P i := by
  refine le_csInf ?_ ?_
  · refine ⟨h (P.points (Fin.castSucc i)), ?_⟩
    refine ⟨P.points (Fin.castSucc i), ?_, rfl⟩
    exact ⟨le_rfl, le_of_lt (P.mono (Fin.castSucc_lt_succ (i := i)))⟩
  · intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hxIcc : x ∈ Set.Icc a b := IntervalPartition.subinterval_subset P i hx
    exact hmin x hxIcc

/-- If a function lies between `-M` and `M` on the ambient interval, its upper tag minus
its lower tag is at most `2 * M` on each partition cell. -/
public lemma upperTag_sub_lowerTag_le_two_mul {a b : ℝ} {h : ℝ → ℝ} {M : ℝ} {P : IntervalPartition a b}
    (hmin : ∀ x ∈ Set.Icc a b, -M ≤ h x)
    (hmax : ∀ x ∈ Set.Icc a b, h x ≤ M) (i : Fin P.n) :
    upperTag h P i - lowerTag h P i ≤ 2 * M := by
  have hupper : upperTag h P i ≤ M := upperTag_le_of_forall_le (P := P) (i := i) hmax
  have hlower : -M ≤ lowerTag h P i := neg_le_lowerTag (P := P) (i := i) hmin
  linarith

/-- The difference of the upper and lower Darboux sums is the sum of the differences
of the tags weighted by the corresponding subinterval lengths. -/
public lemma upperDarbouxSum_sub_lowerDarbouxSum (h : ℝ → ℝ) (P : IntervalPartition a b) :
    upperDarbouxSum h P - lowerDarbouxSum h P =
      ∑ j : Fin P.n, (upperTag h P j - lowerTag h P j) * P.delta j := by
  simp only [upperDarbouxSum, lowerDarbouxSum, Finset.sum_sub_distrib, sub_mul]

/-- If the upper and lower tags agree off cell `i` and differ there by at most `C`,
the upper Darboux sum minus the lower Darboux sum is at most `C * P.delta i`. -/
public lemma upperDarbouxSum_sub_lowerDarbouxSum_le_of_tags_eq_off {h : ℝ → ℝ} {C : ℝ}
    (P : IntervalPartition a b) (i : Fin P.n)
    (hoff : ∀ j : Fin P.n, j ≠ i → upperTag h P j = lowerTag h P j)
    (hi : upperTag h P i - lowerTag h P i ≤ C) :
    upperDarbouxSum h P - lowerDarbouxSum h P ≤ C * P.delta i := by
  classical
  rw [upperDarbouxSum_sub_lowerDarbouxSum, Finset.sum_eq_single i]
  · exact mul_le_mul_of_nonneg_right hi
      (sub_nonneg.mpr (le_of_lt (P.mono (Fin.castSucc_lt_succ (i := i)))))
  · intro j _ hji
    simp [hoff j hji]
  · simp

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

@[expose] public section

variable {a b : ℝ}

open scoped BigOperators

/-- The lower Darboux integral is the supremum of the lower sums over all interval partitions. -/
noncomputable def lowerDarbouxIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup (Set.range (fun P : IntervalPartition a b => lowerDarbouxSum f P))

/-- The upper Darboux integral is the infimum of the upper sums over all interval partitions. -/
noncomputable def upperDarbouxIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sInf (Set.range (fun P : IntervalPartition a b => upperDarbouxSum f P))

/-- The sum of the subinterval lengths of a partition is the difference of its endpoints. -/
lemma IntervalPartition.sum_delta (P : IntervalPartition a b) :
    (∑ i : Fin P.n, P.delta i) = b - a := by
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
  have h := sum_succ_sub_castSucc (g := P.points)
  simpa [IntervalPartition.delta, P.left_eq, P.right_eq, Fin.last] using h

/-- The total mesh length of a partition of the unit interval is one. -/
lemma IntervalPartition.sum_delta_unit (P : IntervalPartition 0 1) :
    (∑ i : Fin P.n, P.delta i) = 1 := by
  simpa using (IntervalPartition.sum_delta P)

/-- The one-cell partition of the unit interval with points zero and one. -/
def unitIntervalPartition : IntervalPartition 0 1 :=
  { n := 1
    points := fun i => (i : ℝ)
    mono := by
      intro i j hij
      exact (Nat.cast_lt.mpr hij)
    left_eq := by
      simp
    right_eq := by
      simp }

/-- A partition refines another partition when its point set contains the other point set. -/
def IntervalPartition.IsRefinement (P Q : IntervalPartition a b) : Prop :=
  Set.range P.points ⊆ Set.range Q.points

/-- Refinement increases the lower Darboux sum and decreases the upper Darboux sum of a bounded function. -/
lemma lower_upper_sum_refinement {f : ℝ → ℝ} {a b : ℝ}
    (hbound : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    {P Q : IntervalPartition a b} (hPQ : IntervalPartition.IsRefinement P Q) :
    lowerDarbouxSum f P ≤ lowerDarbouxSum f Q ∧
      upperDarbouxSum f Q ≤ upperDarbouxSum f P := by
  classical
  rcases hbound with ⟨M, hM⟩
  have hmin : ∀ x ∈ Set.Icc a b, -M ≤ f x := by
    intro x hx
    exact (abs_le.mp (hM x hx)).1
  have hmax : ∀ x ∈ Set.Icc a b, f x ≤ M := by
    intro x hx
    exact (abs_le.mp (hM x hx)).2

  have subinterval_subset (R : IntervalPartition a b) (i : Fin R.n) :
      Set.Icc (R.points (Fin.castSucc i)) (R.points i.succ) ⊆ Set.Icc a b := by
    intro x hx
    rcases hx with ⟨hx1, hx2⟩
    have hmono : Monotone R.points := R.mono.monotone
    have hleft : a ≤ R.points (Fin.castSucc i) := by
      have h0 : R.points 0 ≤ R.points (Fin.castSucc i) := hmono (Fin.zero_le _)
      simpa [R.left_eq] using h0
    have hright : R.points i.succ ≤ b := by
      have hlast : R.points i.succ ≤ R.points (Fin.last R.n) := hmono (Fin.le_last _)
      simpa [R.right_eq, Fin.last] using hlast
    exact ⟨le_trans hleft hx1, le_trans hx2 hright⟩

  have hnonempty (R : IntervalPartition a b) (i : Fin R.n) :
      (f '' Set.Icc (R.points (Fin.castSucc i)) (R.points i.succ)).Nonempty := by
    have hle : R.points (Fin.castSucc i) ≤ R.points i.succ :=
      le_of_lt (R.mono (Fin.castSucc_lt_succ (i := i)))
    refine ⟨f (R.points (Fin.castSucc i)), ?_⟩
    exact ⟨R.points (Fin.castSucc i), ⟨le_rfl, hle⟩, rfl⟩

  have hbddBelow (R : IntervalPartition a b) (i : Fin R.n) :
      BddBelow (f '' Set.Icc (R.points (Fin.castSucc i)) (R.points i.succ)) := by
    refine ⟨-M, ?_⟩
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact hmin x (subinterval_subset R i hx)

  have hbddAbove (R : IntervalPartition a b) (i : Fin R.n) :
      BddAbove (f '' Set.Icc (R.points (Fin.castSucc i)) (R.points i.succ)) := by
    refine ⟨M, ?_⟩
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact hmax x (subinterval_subset R i hx)

  have lowerTag_mono {i : Fin P.n} {q : Fin Q.n}
      (hsub : Set.Icc (Q.points (Fin.castSucc q)) (Q.points q.succ) ⊆
        Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)) :
      lowerTag f P i ≤ lowerTag f Q q := by
    have hsubset :
        f '' Set.Icc (Q.points (Fin.castSucc q)) (Q.points q.succ) ⊆
          f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ) := by
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨x, hsub hx, rfl⟩
    have hle :
        sInf (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)) ≤
          sInf (f '' Set.Icc (Q.points (Fin.castSucc q)) (Q.points q.succ)) :=
      csInf_le_csInf (hbddBelow P i) (hnonempty Q q) hsubset
    simpa [lowerTag] using hle

  have upperTag_mono {i : Fin P.n} {q : Fin Q.n}
      (hsub : Set.Icc (Q.points (Fin.castSucc q)) (Q.points q.succ) ⊆
        Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)) :
      upperTag f Q q ≤ upperTag f P i := by
    have hsubset :
        f '' Set.Icc (Q.points (Fin.castSucc q)) (Q.points q.succ) ⊆
          f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ) := by
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨x, hsub hx, rfl⟩
    have hle :
        sSup (f '' Set.Icc (Q.points (Fin.castSucc q)) (Q.points q.succ)) ≤
          sSup (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)) :=
      csSup_le_csSup (hbddAbove P i) (hnonempty Q q) hsubset
    simpa [upperTag] using hle

  have hk : ∀ i : Fin (P.n + 1), ∃ j : Fin (Q.n + 1), Q.points j = P.points i := by
    intro i
    have : P.points i ∈ Set.range Q.points := hPQ ⟨i, rfl⟩
    rcases this with ⟨j, hj⟩
    exact ⟨j, hj⟩
  classical
  choose k hk_eq using hk
  have hk_mono : StrictMono k := by
    intro i j hij
    have hP : P.points i < P.points j := P.mono hij
    have hQ : Q.points (k i) < Q.points (k j) := by simpa [hk_eq] using hP
    have hmonoQ : Monotone Q.points := Q.mono.monotone
    by_contra hnot
    have hle : k j ≤ k i := le_of_not_gt hnot
    have hle' : Q.points (k j) ≤ Q.points (k i) := hmonoQ hle
    exact (not_lt_of_ge hle') hQ
  have hk0 : k 0 = 0 := by
    have h0 : Q.points (k 0) = Q.points 0 := by
      simpa [P.left_eq, Q.left_eq] using (hk_eq 0)
    exact (Q.mono.injective h0)
  have hklast : k (Fin.last P.n) = Fin.last Q.n := by
    have hlast : Q.points (k (Fin.last P.n)) = Q.points (Fin.last Q.n) := by
      simpa [P.right_eq, Q.right_eq, Fin.last] using (hk_eq (Fin.last P.n))
    exact (Q.mono.injective hlast)

  have sum_Ico_succ_sub (g : ℕ → ℝ) (m n : ℕ) (hmn : m ≤ n) :
      (Finset.sum (Finset.Ico m n) fun q => g (q + 1) - g q) = g n - g m := by
    have h :
        ∀ t : ℕ,
          (Finset.sum (Finset.Ico m (m + t)) fun q => g (q + 1) - g q) = g (m + t) - g m := by
      intro t
      induction t with
      | zero =>
          simp
      | succ t ih =>
          have hm : m ≤ m + t := Nat.le_add_right _ _
          have hmt : m + t ≤ m + t + 1 := Nat.le_succ _
          have hstep :=
            (Finset.sum_Ico_consecutive (f := fun q => g (q + 1) - g q) hm hmt).symm
          calc
            Finset.sum (Finset.Ico m (m + t + 1)) (fun q => g (q + 1) - g q)
                =
                Finset.sum (Finset.Ico m (m + t)) (fun q => g (q + 1) - g q) +
                  Finset.sum (Finset.Ico (m + t) (m + t + 1)) (fun q => g (q + 1) - g q) := by
                  simpa [Nat.add_assoc] using hstep
            _ =
                Finset.sum (Finset.Ico m (m + t)) (fun q => g (q + 1) - g q) +
                  (g (m + t + 1) - g (m + t)) := by
                  simp
            _ = (g (m + t) - g m) + (g (m + t + 1) - g (m + t)) := by
                  rw [ih]
            _ = g (m + t + 1) - g m := by ring
    have h' := h (n - m)
    simpa [Nat.add_sub_of_le hmn] using h'

  have delta_eq_sum_refine (i : Fin P.n) :
      P.delta i =
        Finset.sum (Finset.Ico (k (Fin.castSucc i)).val (k i.succ).val) fun q =>
          if hq : q < Q.n then Q.delta ⟨q, hq⟩ else 0 := by
    classical
    let m : ℕ := (k (Fin.castSucc i)).val
    let n : ℕ := (k i.succ).val
    have hmn : m ≤ n := by
      have hlt : k (Fin.castSucc i) < k i.succ := hk_mono (Fin.castSucc_lt_succ (i := i))
      exact Nat.le_of_lt (Fin.lt_def.mp hlt)
    have hn_le : n ≤ Q.n := Nat.lt_succ_iff.mp (k i.succ).isLt
    have hm_le : m ≤ Q.n := Nat.lt_succ_iff.mp (k (Fin.castSucc i)).isLt
    let g : ℕ → ℝ := fun t =>
      if ht : t ≤ Q.n then Q.points ⟨t, Nat.lt_succ_iff.mpr ht⟩ else Q.points (Fin.last Q.n)
    have g_eq {t : ℕ} (ht : t ≤ Q.n) :
        g t = Q.points ⟨t, Nat.lt_succ_iff.mpr ht⟩ := by
      simp [g, ht]
    have g_n : g n = Q.points (k i.succ) := by
      have hfin : (⟨n, Nat.lt_succ_iff.mpr hn_le⟩ : Fin (Q.n + 1)) = k i.succ := by
        apply Fin.ext
        simp [n]
      simp [g_eq, hn_le, hfin]
    have g_m : g m = Q.points (k (Fin.castSucc i)) := by
      have hfin : (⟨m, Nat.lt_succ_iff.mpr hm_le⟩ : Fin (Q.n + 1)) = k (Fin.castSucc i) := by
        apply Fin.ext
        simp [m]
      simp [g_eq, hm_le, hfin]
    have hsum :
        Finset.sum (Finset.Ico m n) (fun q => g (q + 1) - g q) =
          Finset.sum (Finset.Ico m n) (fun q => if hq : q < Q.n then Q.delta ⟨q, hq⟩ else 0) := by
      refine Finset.sum_congr rfl ?_
      intro q hq
      have hq_lt_n : q < n := (Finset.mem_Ico.mp hq).2
      have hq_lt : q < Q.n := lt_of_lt_of_le hq_lt_n hn_le
      have hq_le : q ≤ Q.n := le_of_lt hq_lt
      have hq1_le : q + 1 ≤ Q.n := by
        have hq1_le' : q + 1 ≤ n := Nat.succ_le_of_lt hq_lt_n
        exact le_trans hq1_le' hn_le
      simp [g, hq_le, hq1_le, IntervalPartition.delta, hq_lt]
    have hsum' := sum_Ico_succ_sub g m n hmn
    have hsum'' :
        Finset.sum (Finset.Ico m n) (fun q => if hq : q < Q.n then Q.delta ⟨q, hq⟩ else 0) =
          Q.points (k i.succ) - Q.points (k (Fin.castSucc i)) := by
      calc
        Finset.sum (Finset.Ico m n) (fun q => if hq : q < Q.n then Q.delta ⟨q, hq⟩ else 0)
            = Finset.sum (Finset.Ico m n) (fun q => g (q + 1) - g q) := by
                symm
                exact hsum
        _ = g n - g m := hsum'
        _ = Q.points (k i.succ) - Q.points (k (Fin.castSucc i)) := by
              simp [g_n, g_m]
    have hP : P.delta i = Q.points (k i.succ) - Q.points (k (Fin.castSucc i)) := by
      simp [IntervalPartition.delta, hk_eq]
    have hP' : P.delta i =
        Finset.sum (Finset.Ico m n) (fun q => if hq : q < Q.n then Q.delta ⟨q, hq⟩ else 0) := by
      exact hP.trans hsum''.symm
    simpa [m, n] using hP'

  have block_subinterval_subset {i : Fin P.n} {q : Fin Q.n}
      (hq : q.val ∈ Finset.Ico (k (Fin.castSucc i)).val (k i.succ).val) :
      Set.Icc (Q.points (Fin.castSucc q)) (Q.points q.succ) ⊆
        Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ) := by
    intro x hx
    rcases hx with ⟨hx1, hx2⟩
    have hq_lt_n : q.val < (k i.succ).val := (Finset.mem_Ico.mp hq).2
    have hq_ge : (k (Fin.castSucc i)).val ≤ q.val := (Finset.mem_Ico.mp hq).1
    have hmonoQ : Monotone Q.points := Q.mono.monotone
    have hleft :
        Q.points (k (Fin.castSucc i)) ≤ Q.points (Fin.castSucc q) := by
      have hq_ge' :
          k (Fin.castSucc i) ≤ (Fin.castSucc q : Fin (Q.n + 1)) := by
        exact (Fin.le_iff_val_le_val).mpr hq_ge
      exact hmonoQ hq_ge'
    have hright :
        Q.points q.succ ≤ Q.points (k i.succ) := by
      have hq_succ_le : (q.val + 1) ≤ (k i.succ).val := Nat.succ_le_of_lt hq_lt_n
      have hq_succ_le' : (q.succ : Fin (Q.n + 1)) ≤ k i.succ := by
        exact (Fin.le_iff_val_le_val).mpr hq_succ_le
      exact hmonoQ hq_succ_le'
    have hk_left : Q.points (k (Fin.castSucc i)) = P.points (Fin.castSucc i) := hk_eq _
    have hk_right : Q.points (k i.succ) = P.points i.succ := hk_eq _
    exact ⟨by
      have := le_trans (by simpa [hk_left] using hleft) hx1
      exact this, by
      have := le_trans hx2 (by simpa [hk_right] using hright)
      exact this⟩

  -- TODO: use `k` to decompose each `P.delta` as a sum of `Q.delta` over
  -- consecutive blocks, then compare tags via `lowerTag_mono` and `upperTag_mono`.
  -- This yields the required inequalities for lower and upper sums.
  have hdelta_nonneg (q : Fin Q.n) : 0 ≤ Q.delta q := by
    refine sub_nonneg.mpr ?_
    exact le_of_lt (Q.mono (Fin.castSucc_lt_succ (i := q)))

  let F_lower : ℕ → ℝ := fun q =>
    if hq : q < Q.n then lowerTag f Q ⟨q, hq⟩ * Q.delta ⟨q, hq⟩ else 0
  let F_upper : ℕ → ℝ := fun q =>
    if hq : q < Q.n then upperTag f Q ⟨q, hq⟩ * Q.delta ⟨q, hq⟩ else 0

  have lower_block_sum_le (i : Fin P.n) :
      lowerTag f P i * P.delta i ≤
        Finset.sum (Finset.Ico (k (Fin.castSucc i)).val (k i.succ).val)
          (fun q => F_lower q) := by
    classical
    calc
      lowerTag f P i * P.delta i
          =
          lowerTag f P i *
            Finset.sum (Finset.Ico (k (Fin.castSucc i)).val (k i.succ).val)
              (fun q => if hq : q < Q.n then Q.delta ⟨q, hq⟩ else 0) := by
            simp [delta_eq_sum_refine]
      _ =
          Finset.sum (Finset.Ico (k (Fin.castSucc i)).val (k i.succ).val)
            (fun q => lowerTag f P i * (if hq : q < Q.n then Q.delta ⟨q, hq⟩ else 0)) := by
            simpa using
              (Finset.mul_sum
                (s := Finset.Ico (k (Fin.castSucc i)).val (k i.succ).val)
                (f := fun q => if hq : q < Q.n then Q.delta ⟨q, hq⟩ else 0)
                (a := lowerTag f P i))
      _ ≤
          Finset.sum (Finset.Ico (k (Fin.castSucc i)).val (k i.succ).val)
            (fun q => F_lower q) := by
            refine Finset.sum_le_sum ?_
            intro q hq
            by_cases hq' : q < Q.n
            · have hqmem :
                  (⟨q, hq'⟩ : Fin Q.n).val ∈
                    Finset.Ico (k (Fin.castSucc i)).val (k i.succ).val := by
                simpa using hq
              have hsub :
                  Set.Icc (Q.points (Fin.castSucc (⟨q, hq'⟩ : Fin Q.n)))
                      (Q.points ((⟨q, hq'⟩ : Fin Q.n).succ)) ⊆
                    Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ) :=
                block_subinterval_subset (i := i) (q := ⟨q, hq'⟩) hqmem
              have htag : lowerTag f P i ≤ lowerTag f Q ⟨q, hq'⟩ :=
                lowerTag_mono hsub
              have hmul := mul_le_mul_of_nonneg_right htag (hdelta_nonneg ⟨q, hq'⟩)
              simpa [F_lower, hq'] using hmul
            · simp [F_lower, hq']

  have upper_block_sum_le (i : Fin P.n) :
      Finset.sum (Finset.Ico (k (Fin.castSucc i)).val (k i.succ).val)
        (fun q => F_upper q) ≤
        upperTag f P i * P.delta i := by
    classical
    have hsum_le :
        Finset.sum (Finset.Ico (k (Fin.castSucc i)).val (k i.succ).val)
            (fun q => F_upper q) ≤
          Finset.sum (Finset.Ico (k (Fin.castSucc i)).val (k i.succ).val)
            (fun q => upperTag f P i * (if hq : q < Q.n then Q.delta ⟨q, hq⟩ else 0)) := by
      refine Finset.sum_le_sum ?_
      intro q hq
      by_cases hq' : q < Q.n
      · have hqmem :
            (⟨q, hq'⟩ : Fin Q.n).val ∈
              Finset.Ico (k (Fin.castSucc i)).val (k i.succ).val := by
          simpa using hq
        have hsub :
            Set.Icc (Q.points (Fin.castSucc (⟨q, hq'⟩ : Fin Q.n)))
                (Q.points ((⟨q, hq'⟩ : Fin Q.n).succ)) ⊆
              Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ) :=
          block_subinterval_subset (i := i) (q := ⟨q, hq'⟩) hqmem
        have htag : upperTag f Q ⟨q, hq'⟩ ≤ upperTag f P i :=
          upperTag_mono hsub
        have hmul := mul_le_mul_of_nonneg_right htag (hdelta_nonneg ⟨q, hq'⟩)
        simpa [F_upper, hq'] using hmul
      · simp [F_upper, hq']
    calc
      Finset.sum (Finset.Ico (k (Fin.castSucc i)).val (k i.succ).val)
        (fun q => F_upper q)
          ≤
          Finset.sum (Finset.Ico (k (Fin.castSucc i)).val (k i.succ).val)
            (fun q => upperTag f P i * (if hq : q < Q.n then Q.delta ⟨q, hq⟩ else 0)) := hsum_le
      _ =
          upperTag f P i *
            Finset.sum (Finset.Ico (k (Fin.castSucc i)).val (k i.succ).val)
              (fun q => if hq : q < Q.n then Q.delta ⟨q, hq⟩ else 0) := by
            symm
            simpa using
              (Finset.mul_sum
                (s := Finset.Ico (k (Fin.castSucc i)).val (k i.succ).val)
                (f := fun q => if hq : q < Q.n then Q.delta ⟨q, hq⟩ else 0)
                (a := upperTag f P i))
      _ = upperTag f P i * P.delta i := by
            simp [delta_eq_sum_refine]

  have sum_blocks_eq_range (F : ℕ → ℝ) :
      (∑ i : Fin P.n,
        Finset.sum (Finset.Ico (k (Fin.castSucc i)).val (k i.succ).val)
          (fun q => F q))
        =
        Finset.sum (Finset.Ico 0 (k (Fin.last P.n)).val) (fun q => F q) := by
    classical
    let block : ℕ → ℝ := fun i =>
      if h : i < P.n then
        Finset.sum
          (Finset.Ico (k (Fin.castSucc (⟨i, h⟩ : Fin P.n))).val
            (k (⟨i, h⟩ : Fin P.n).succ).val)
          (fun q => F q)
      else 0
    have hsum_fin :
        (∑ i : Fin P.n,
          Finset.sum (Finset.Ico (k (Fin.castSucc i)).val (k i.succ).val)
            (fun q => F q)) =
          Finset.sum (Finset.range P.n) (fun i => block i) := by
      have hsum_eq :
          (∑ i : Fin P.n,
            Finset.sum (Finset.Ico (k (Fin.castSucc i)).val (k i.succ).val)
              (fun q => F q)) =
            ∑ i : Fin P.n, block i := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        cases' i with i hi'
        simp [block, hi']
      have hsum_range' :
          (∑ i : Fin P.n, block i) =
            Finset.sum (Finset.range P.n) (fun i => block i) := by
        simpa using (Fin.sum_univ_eq_sum_range (f := block) (n := P.n))
      exact hsum_eq.trans hsum_range'
    have hsum_range :
        ∀ t (ht : t ≤ P.n),
          Finset.sum (Finset.range t) (fun i => block i) =
            Finset.sum (Finset.Ico 0 (k ⟨t, Nat.lt_succ_of_le ht⟩).val)
              (fun q => F q) := by
      intro t ht
      induction t with
      | zero =>
          have hzero : (⟨0, Nat.lt_succ_of_le ht⟩ : Fin (P.n + 1)) = 0 := by
            apply Fin.ext
            simp
          simp [hzero, hk0]
      | succ t ih =>
          have ht' : t ≤ P.n := Nat.le_of_succ_le ht
          have ht_lt : t < P.n := Nat.lt_of_succ_le ht
          have hcast :
              (Fin.castSucc (⟨t, ht_lt⟩ : Fin P.n) : Fin (P.n + 1)) =
                ⟨t, Nat.lt_succ_of_le ht'⟩ := by
            apply Fin.ext
            simp
          have hsucc :
              ((⟨t, ht_lt⟩ : Fin P.n).succ : Fin (P.n + 1)) =
                ⟨t + 1, Nat.lt_succ_of_le ht⟩ := by
            apply Fin.ext
            simp
          have hblock :
              block t =
                Finset.sum (Finset.Ico (k ⟨t, Nat.lt_succ_of_le ht'⟩).val
                                    (k ⟨t + 1, Nat.lt_succ_of_le ht⟩).val)
                  (fun q => F q) := by
            simp [block, ht_lt]
          have hle :
              (k ⟨t, Nat.lt_succ_of_le ht'⟩).val ≤
                (k ⟨t + 1, Nat.lt_succ_of_le ht⟩).val := by
            have hlt :
                k ⟨t, Nat.lt_succ_of_le ht'⟩ < k ⟨t + 1, Nat.lt_succ_of_le ht⟩ := by
              apply hk_mono
              exact (Fin.lt_def).mpr (Nat.lt_succ_self t)
            exact le_of_lt (Fin.lt_def.mp hlt)
          calc
            Finset.sum (Finset.range (t + 1)) (fun i => block i)
                = Finset.sum (Finset.range t) (fun i => block i) + block t := by
                    simpa using (Finset.sum_range_succ (f := block) t)
            _ =
                Finset.sum (Finset.Ico 0 (k ⟨t, Nat.lt_succ_of_le ht'⟩).val)
                  (fun q => F q) + block t := by
                    rw [ih ht']
            _ =
                Finset.sum (Finset.Ico 0 (k ⟨t + 1, Nat.lt_succ_of_le ht⟩).val)
                  (fun q => F q) := by
                    have hconsec :=
                      (Finset.sum_Ico_consecutive (f := F) (m := 0)
                        (n := (k ⟨t, Nat.lt_succ_of_le ht'⟩).val)
                        (k := (k ⟨t + 1, Nat.lt_succ_of_le ht⟩).val)
                        (Nat.zero_le _) hle)
                    simpa [hblock] using hconsec
    have hsum_final :
        Finset.sum (Finset.range P.n) (fun i => block i) =
          Finset.sum (Finset.Ico 0 (k (Fin.last P.n)).val) (fun q => F q) := by
      have h := hsum_range P.n le_rfl
      have hlast' :
          (⟨P.n, Nat.lt_succ_of_le le_rfl⟩ : Fin (P.n + 1)) = Fin.last P.n := by
        apply Fin.ext
        simp [Fin.last]
      simpa [hlast'] using h
    exact hsum_fin.trans hsum_final

  have hlower :
      lowerDarbouxSum f P ≤ lowerDarbouxSum f Q := by
    have hsum_lower :
        lowerDarbouxSum f P ≤
          Finset.sum (Finset.Ico 0 Q.n) (fun q => F_lower q) := by
      calc
        lowerDarbouxSum f P
            ≤ ∑ i : Fin P.n,
                Finset.sum (Finset.Ico (k (Fin.castSucc i)).val (k i.succ).val)
                  (fun q => F_lower q) := by
                  simpa [lowerDarbouxSum] using
                    (Finset.sum_le_sum (by
                      intro i hi
                      exact lower_block_sum_le i))
        _ =
            Finset.sum (Finset.Ico 0 (k (Fin.last P.n)).val) (fun q => F_lower q) := by
              exact sum_blocks_eq_range F_lower
        _ =
            Finset.sum (Finset.Ico 0 (Fin.last Q.n).val) (fun q => F_lower q) := by
              simp [hklast]
        _ = Finset.sum (Finset.Ico 0 Q.n) (fun q => F_lower q) := by
              simp [Fin.last]
    have hsum_lower_fin :
        lowerDarbouxSum f Q =
          Finset.sum (Finset.Ico 0 Q.n) (fun q => F_lower q) := by
      have hsum_eq :
          lowerDarbouxSum f Q = ∑ q : Fin Q.n, F_lower q := by
        unfold lowerDarbouxSum
        refine Finset.sum_congr rfl ?_
        intro q hq
        have hq' : (⟨(q : ℕ), q.isLt⟩ : Fin Q.n) = q := by
          apply Fin.ext
          simp
        simp [F_lower, q.isLt, hq']
      have hsum_range :
          (∑ q : Fin Q.n, F_lower q) =
            Finset.sum (Finset.range Q.n) (fun q => F_lower q) := by
        simpa using (Fin.sum_univ_eq_sum_range (f := F_lower) (n := Q.n))
      have hsum_range' :
          (∑ q : Fin Q.n, F_lower q) =
            Finset.sum (Finset.Ico 0 Q.n) (fun q => F_lower q) := by
        have hsum_range' := hsum_range
        rw [Finset.range_eq_Ico] at hsum_range'
        exact hsum_range'
      exact hsum_eq.trans hsum_range'
    calc
      lowerDarbouxSum f P ≤
          Finset.sum (Finset.Ico 0 Q.n) (fun q => F_lower q) := hsum_lower
      _ = lowerDarbouxSum f Q := by
            symm
            exact hsum_lower_fin

  have hupper :
      upperDarbouxSum f Q ≤ upperDarbouxSum f P := by
    have hsum_upper :
        Finset.sum (Finset.Ico 0 Q.n) (fun q => F_upper q) ≤ upperDarbouxSum f P := by
      calc
        Finset.sum (Finset.Ico 0 Q.n) (fun q => F_upper q)
            = Finset.sum (Finset.Ico 0 (Fin.last Q.n).val) (fun q => F_upper q) := by
                  simp [Fin.last]
        _ = Finset.sum (Finset.Ico 0 (k (Fin.last P.n)).val) (fun q => F_upper q) := by
              simp [hklast]
        _ = ∑ i : Fin P.n,
                Finset.sum (Finset.Ico (k (Fin.castSucc i)).val (k i.succ).val)
                  (fun q => F_upper q) := by
              symm
              exact sum_blocks_eq_range F_upper
        _ ≤ ∑ i : Fin P.n, upperTag f P i * P.delta i := by
              simpa [upperDarbouxSum] using
                (Finset.sum_le_sum (by
                  intro i hi
                  exact upper_block_sum_le i))
        _ = upperDarbouxSum f P := by
              simp [upperDarbouxSum]
    have hsum_upper_fin :
        upperDarbouxSum f Q =
          Finset.sum (Finset.Ico 0 Q.n) (fun q => F_upper q) := by
      have hsum_eq :
          upperDarbouxSum f Q = ∑ q : Fin Q.n, F_upper q := by
        unfold upperDarbouxSum
        refine Finset.sum_congr rfl ?_
        intro q hq
        have hq' : (⟨(q : ℕ), q.isLt⟩ : Fin Q.n) = q := by
          apply Fin.ext
          simp
        simp [F_upper, q.isLt, hq']
      have hsum_range :
          (∑ q : Fin Q.n, F_upper q) =
            Finset.sum (Finset.range Q.n) (fun q => F_upper q) := by
        simpa using (Fin.sum_univ_eq_sum_range (f := F_upper) (n := Q.n))
      have hsum_range' :
          (∑ q : Fin Q.n, F_upper q) =
            Finset.sum (Finset.Ico 0 Q.n) (fun q => F_upper q) := by
        have hsum_range' := hsum_range
        rw [Finset.range_eq_Ico] at hsum_range'
        exact hsum_range'
      exact hsum_eq.trans hsum_range'
    calc
      upperDarbouxSum f Q =
          Finset.sum (Finset.Ico 0 Q.n) (fun q => F_upper q) := hsum_upper_fin
      _ ≤ upperDarbouxSum f P := hsum_upper

  exact ⟨hlower, hupper⟩

/-- Every closed real interval with ordered endpoints admits a partition, including a zero-cell partition when the endpoints agree. -/
lemma intervalPartition_nonempty {a b : ℝ} (hab : a ≤ b) :
    Nonempty (IntervalPartition a b) := by
  classical
  by_cases h : a = b
  · refine ⟨{ n := 0, points := fun _ => a, mono := ?_, left_eq := rfl, right_eq := by simp [h] }⟩
    simpa using (Subsingleton.strictMono (f := fun _ : Fin 1 => a))
  · have hlt : a < b := lt_of_le_of_ne hab h
    refine  ⟨
      {
        n := 1,
        points := fun i => if (i : ℕ) = 0 then a else b,
        mono := ?_, left_eq := by simp, right_eq := by simp }
      ⟩
    refine
      (Fin.strictMono_iff_lt_succ
        (f := fun i : Fin 2 => if (i : ℕ) = 0 then a else b)).2 ?_
    intro i
    have hi : i = 0 := Fin.eq_zero i
    simp [hi, hlt]

/-- Any two partitions of the same interval have a common refinement. -/
lemma intervalPartition_common_refinement {a b : ℝ} (P1 P2 : IntervalPartition a b) :
    ∃ Q : IntervalPartition a b,
      IntervalPartition.IsRefinement P1 Q ∧ IntervalPartition.IsRefinement P2 Q := by
  classical
  let s : Finset ℝ :=
    Finset.image P1.points Finset.univ ∪ Finset.image P2.points Finset.univ
  have ha_mem : a ∈ s := by
    have : a ∈ Finset.image P1.points Finset.univ := by
      refine Finset.mem_image.mpr ?_
      refine ⟨0, by simp, ?_⟩
      simp [P1.left_eq]
    exact Finset.mem_union.mpr (Or.inl this)
  have hs_nonempty : s.Nonempty := ⟨a, ha_mem⟩
  have hs_card_pos : 0 < s.card := Finset.card_pos.mpr hs_nonempty
  let k : ℕ := s.card
  have hk : s.card = k := rfl
  let n : ℕ := k - 1
  have hnk : n + 1 = k := by
    dsimp [n, k]
    exact Nat.succ_pred_eq_of_pos hs_card_pos
  let points : Fin (n + 1) → ℝ := fun i => s.orderEmbOfFin hk (Fin.cast hnk i)
  have hmono : StrictMono points :=
    (s.orderEmbOfFin hk).strictMono.comp (Fin.cast_strictMono hnk)
  have hleft_le : ∀ x ∈ s, a ≤ x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
      have hmonoP1 : Monotone P1.points := P1.mono.monotone
      have h0 : P1.points 0 ≤ P1.points i := hmonoP1 (Fin.zero_le _)
      simpa [P1.left_eq] using h0
    · rcases Finset.mem_image.mp hx2 with ⟨i, _, rfl⟩
      have hmonoP2 : Monotone P2.points := P2.mono.monotone
      have h0 : P2.points 0 ≤ P2.points i := hmonoP2 (Fin.zero_le _)
      simpa [P2.left_eq] using h0
  have hright_le : ∀ x ∈ s, x ≤ b := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
      have hmonoP1 : Monotone P1.points := P1.mono.monotone
      have hlast : P1.points i ≤ P1.points (Fin.last P1.n) := hmonoP1 (Fin.le_last _)
      have hlast' := hlast
      simp [P1.right_eq, Fin.last] at hlast'
      exact hlast'
    · rcases Finset.mem_image.mp hx2 with ⟨i, _, rfl⟩
      have hmonoP2 : Monotone P2.points := P2.mono.monotone
      have hlast : P2.points i ≤ P2.points (Fin.last P2.n) := hmonoP2 (Fin.le_last _)
      have hlast' := hlast
      simp [P2.right_eq, Fin.last] at hlast'
      exact hlast'
  have hmin : s.min' hs_nonempty = a := by
    refine (Finset.min'_eq_iff (s:=s) (H:=hs_nonempty) a).2 ?_
    refine ⟨ha_mem, ?_⟩
    intro x hx
    exact hleft_le x hx
  have hb_mem : b ∈ s := by
    have : b ∈ Finset.image P1.points Finset.univ := by
      refine Finset.mem_image.mpr ?_
      refine ⟨Fin.last P1.n, by simp, ?_⟩
      simp [P1.right_eq, Fin.last]
    exact Finset.mem_union.mpr (Or.inl this)
  have hmax : s.max' hs_nonempty = b := by
    refine (Finset.max'_eq_iff (s:=s) (H:=hs_nonempty) b).2 ?_
    refine ⟨hb_mem, ?_⟩
    intro x hx
    exact hright_le x hx
  have hleft_eq : points 0 = a := by
    have hz : 0 < k := hs_card_pos
    have h0 : (Fin.cast hnk 0 : Fin k) = ⟨0, hz⟩ := by
      apply Fin.ext
      simp
    calc
      points 0 = s.orderEmbOfFin hk (Fin.cast hnk 0) := rfl
      _ = s.orderEmbOfFin hk ⟨0, hz⟩ := by simp [h0]
      _ = s.min' hs_nonempty := by
            simpa [hk] using (Finset.orderEmbOfFin_zero (s:=s) (h:=hk) hz)
      _ = a := hmin
  have hright_eq : points (Fin.last n) = b := by
    have hz : 0 < k := hs_card_pos
    have hlast : (Fin.cast hnk (Fin.last n) : Fin k) =
        ⟨k - 1, Nat.sub_lt hz (Nat.succ_pos 0)⟩ := by
      apply Fin.ext
      simp [n, k]
    calc
      points (Fin.last n) = s.orderEmbOfFin hk (Fin.cast hnk (Fin.last n)) := rfl
      _ = s.orderEmbOfFin hk ⟨k - 1, Nat.sub_lt hz (Nat.succ_pos 0)⟩ := by
            simp [hlast]
      _ = s.max' hs_nonempty := by
            simpa [hk] using (Finset.orderEmbOfFin_last (s:=s) (h:=hk) hz)
      _ = b := hmax
  let Q : IntervalPartition a b :=
    { n := n
      points := points
      mono := hmono
      left_eq := hleft_eq
      right_eq := by
        simpa [Fin.last] using hright_eq }
  have hsurj : Function.Surjective (Fin.cast hnk) := by
    intro i
    refine ⟨Fin.cast hnk.symm i, ?_⟩
    simp
  have hrange : Set.range points = (s : Set ℝ) := by
    have hrange' : Set.range points = Set.range (s.orderEmbOfFin hk) := by
      simpa [points] using! (Function.Surjective.range_comp hsurj (s.orderEmbOfFin hk))
    simpa [Finset.range_orderEmbOfFin (s:=s) (h:=hk)] using! hrange'
  have hP1 : IntervalPartition.IsRefinement P1 Q := by
    intro x hx
    rcases hx with ⟨i, rfl⟩
    have : P1.points i ∈ (s : Set ℝ) := by
      have : P1.points i ∈ s := by
        apply Finset.mem_union.mpr
        left
        refine Finset.mem_image.mpr ?_
        exact ⟨i, by simp, rfl⟩
      simpa using this
    simpa [Q, hrange] using this
  have hP2 : IntervalPartition.IsRefinement P2 Q := by
    intro x hx
    rcases hx with ⟨i, rfl⟩
    have : P2.points i ∈ (s : Set ℝ) := by
      have : P2.points i ∈ s := by
        apply Finset.mem_union.mpr
        right
        refine Finset.mem_image.mpr ?_
        exact ⟨i, by simp, rfl⟩
      simpa using this
    simpa [Q, hrange] using this
  exact ⟨Q, hP1, hP2⟩

/-- A real function with two-sided bounds on a closed interval has a uniform absolute-value bound there. -/
lemma bounded_of_between {f : ℝ → ℝ} {a b m M : ℝ}
    (hmin : ∀ x ∈ Set.Icc a b, m ≤ f x) (hmax : ∀ x ∈ Set.Icc a b, f x ≤ M) :
    ∃ B : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ B := by
  refine ⟨max (-m) M, ?_⟩
  intro x hx
  by_cases hfx : 0 ≤ f x
  · have hM := hmax x hx
    calc
      |f x| = f x := abs_of_nonneg hfx
      _ ≤ M := hM
      _ ≤ max (-m) M := le_max_right _ _
  · have hfxneg : f x < 0 := lt_of_not_ge hfx
    have hminx := hmin x hx
    have hneg : -f x ≤ -m := by
      exact neg_le_neg hminx
    calc
      |f x| = -f x := abs_of_neg hfxneg
      _ ≤ -m := hneg
      _ ≤ max (-m) M := le_max_left _ _

/-- For a function bounded on a closed interval, every lower Darboux sum is at most every upper Darboux sum. -/
lemma lower_sum_le_upper_sum_any {f : ℝ → ℝ} {a b m M : ℝ}
    (hmin : ∀ x ∈ Set.Icc a b, m ≤ f x) (hmax : ∀ x ∈ Set.Icc a b, f x ≤ M)
    (P1 P2 : IntervalPartition a b) :
    lowerDarbouxSum f P1 ≤ upperDarbouxSum f P2 := by
  classical
  have hbound : ∃ B : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ B :=
    bounded_of_between hmin hmax
  rcases intervalPartition_common_refinement P1 P2 with ⟨Q, hP1Q, hP2Q⟩
  have href1 := lower_upper_sum_refinement (f := f) (a := a) (b := b) hbound hP1Q
  have href2 := lower_upper_sum_refinement (f := f) (a := a) (b := b) hbound hP2Q
  have hmid :=
    (lower_upper_sum_bounds (f := f) (a := a) (b := b) (m := m) (M := M) hmin hmax Q).2.1
  exact le_trans href1.1 (le_trans hmid href2.2)

/-- Two-sided bounds on a function bound its lower and upper Darboux integrals by the corresponding constant integrals. -/
lemma lower_upper_integral_bounds {f : ℝ → ℝ} {a b m M : ℝ}
    (hab : a ≤ b) (hmin : ∀ x ∈ Set.Icc a b, m ≤ f x)
    (hmax : ∀ x ∈ Set.Icc a b, f x ≤ M) :
    m * (b - a) ≤ lowerDarbouxIntegral f a b ∧
      lowerDarbouxIntegral f a b ≤ upperDarbouxIntegral f a b ∧
      upperDarbouxIntegral f a b ≤ M * (b - a) := by
  classical
  obtain ⟨P0⟩ := intervalPartition_nonempty (a := a) (b := b) hab
  have hBddAbove :
      BddAbove (Set.range (fun P : IntervalPartition a b => lowerDarbouxSum f P)) := by
    refine ⟨M * (b - a), ?_⟩
    intro y hy
    rcases hy with ⟨P, rfl⟩
    have hsum :=
      lower_upper_sum_bounds (f := f) (a := a) (b := b) (m := m) (M := M) hmin hmax P
    exact le_trans hsum.2.1 hsum.2.2
  have hBddBelow :
      BddBelow (Set.range (fun P : IntervalPartition a b => upperDarbouxSum f P)) := by
    refine ⟨m * (b - a), ?_⟩
    intro y hy
    rcases hy with ⟨P, rfl⟩
    have h := lower_upper_sum_bounds (f := f) (a := a) (b := b) (m := m) (M := M) hmin hmax P
    exact le_trans h.1 h.2.1
  have hnonempty_lower :
      (Set.range (fun P : IntervalPartition a b => lowerDarbouxSum f P)).Nonempty := by
    refine ⟨lowerDarbouxSum f P0, ?_⟩
    exact ⟨P0, rfl⟩
  have hnonempty_upper :
      (Set.range (fun P : IntervalPartition a b => upperDarbouxSum f P)).Nonempty := by
    refine ⟨upperDarbouxSum f P0, ?_⟩
    exact ⟨P0, rfl⟩
  have hlower : m * (b - a) ≤ lowerDarbouxIntegral f a b := by
    have hsum :=
      lower_upper_sum_bounds (f := f) (a := a) (b := b) (m := m) (M := M) hmin hmax P0
    have hmem :
        lowerDarbouxSum f P0 ∈
          Set.range (fun P : IntervalPartition a b => lowerDarbouxSum f P) := ⟨P0, rfl⟩
    have hsup : lowerDarbouxSum f P0 ≤ lowerDarbouxIntegral f a b := by
      have hsup' :
          lowerDarbouxSum f P0 ≤
            sSup (Set.range (fun P : IntervalPartition a b => lowerDarbouxSum f P)) := by
        exact le_csSup hBddAbove hmem
      simpa [lowerDarbouxIntegral] using hsup'
    exact le_trans hsum.1 hsup
  have hupper : upperDarbouxIntegral f a b ≤ M * (b - a) := by
    have hsum :=
      lower_upper_sum_bounds (f := f) (a := a) (b := b) (m := m) (M := M) hmin hmax P0
    have hmem :
        upperDarbouxSum f P0 ∈
          Set.range (fun P : IntervalPartition a b => upperDarbouxSum f P) := ⟨P0, rfl⟩
    have hinf : upperDarbouxIntegral f a b ≤ upperDarbouxSum f P0 := by
      have hinf' :
          sInf (Set.range (fun P : IntervalPartition a b => upperDarbouxSum f P))
            ≤ upperDarbouxSum f P0 := by
        exact csInf_le hBddBelow hmem
      simpa [upperDarbouxIntegral] using hinf'
    exact le_trans hinf hsum.2.2
  have hmid : lowerDarbouxIntegral f a b ≤ upperDarbouxIntegral f a b := by
    have hle :
        ∀ y ∈ Set.range (fun P : IntervalPartition a b => lowerDarbouxSum f P),
          y ≤ upperDarbouxIntegral f a b := by
      intro y hy
      rcases hy with ⟨P1, rfl⟩
      have hle' :
          lowerDarbouxSum f P1 ≤
            sInf (Set.range (fun P : IntervalPartition a b => upperDarbouxSum f P)) := by
        refine le_csInf hnonempty_upper ?_
        intro z hz
        rcases hz with ⟨P2, rfl⟩
        exact lower_sum_le_upper_sum_any (f := f) (a := a) (b := b) (m := m) (M := M)
          hmin hmax P1 P2
      simpa [upperDarbouxIntegral] using hle'
    have hsup :
        sSup (Set.range (fun P : IntervalPartition a b => lowerDarbouxSum f P))
          ≤ upperDarbouxIntegral f a b :=
      csSup_le hnonempty_lower hle
    simpa [lowerDarbouxIntegral] using hsup
  exact ⟨hlower, hmid, hupper⟩

/-- A function is Riemann integrable on a closed interval when it is bounded there and its lower and upper Darboux integrals agree. -/
def RiemannIntegrableOn (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M) ∧
    lowerDarbouxIntegral f a b = upperDarbouxIntegral f a b

/-- The set of real functions that are Riemann integrable on a given closed interval. -/
def riemannIntegrableFunctions (a b : ℝ) : Set (ℝ → ℝ) :=
  {f | RiemannIntegrableOn f a b}

/-- The Riemann integral of an integrable function is its lower Darboux integral, equal to its upper Darboux integral. -/
noncomputable def riemannIntegral (f : ℝ → ℝ) (a b : ℝ)
    (hf : RiemannIntegrableOn f a b) : ℝ :=
  by
    classical
    -- The witness `hf` certifies integrability but the value is given by the
    -- lower Darboux integral.
    let _ := hf
    exact lowerDarbouxIntegral f a b

/-- Pointwise two-sided bounds on an integrable function bound its Riemann integral by the corresponding constant integrals. -/
lemma riemannIntegral_bounds {f : ℝ → ℝ} {a b m M : ℝ}
    (hab : a ≤ b) (hf : RiemannIntegrableOn f a b)
    (hmin : ∀ x ∈ Set.Icc a b, m ≤ f x) (hmax : ∀ x ∈ Set.Icc a b, f x ≤ M) :
    m * (b - a) ≤ riemannIntegral f a b hf ∧
      riemannIntegral f a b hf ≤ M * (b - a) := by
  classical
  rcases hf with ⟨_, hEq⟩
  have hbounds :=
    lower_upper_integral_bounds (f := f) (a := a) (b := b) (m := m) (M := M) hab hmin hmax
  constructor
  · simpa [riemannIntegral] using hbounds.1
  · have hupper : upperDarbouxIntegral f a b ≤ M * (b - a) := hbounds.2.2
    have hlower : lowerDarbouxIntegral f a b ≤ M * (b - a) := by
      simpa [hEq] using hupper
    simpa [riemannIntegral] using hlower

/-- A constant function is Riemann integrable on every closed interval with ordered endpoints, with integral equal to the constant times the interval length. -/
lemma constant_function_riemannIntegral (c a b : ℝ) (hab : a ≤ b) :
    ∃ hf : RiemannIntegrableOn (fun _ : ℝ => c) a b,
      riemannIntegral (fun _ : ℝ => c) a b hf = c * (b - a) := by
  classical
  have hbounds :
      c * (b - a) ≤ lowerDarbouxIntegral (fun _ : ℝ => c) a b ∧
        lowerDarbouxIntegral (fun _ : ℝ => c) a b ≤
            upperDarbouxIntegral (fun _ : ℝ => c) a b ∧
        upperDarbouxIntegral (fun _ : ℝ => c) a b ≤ c * (b - a) := by
    simpa using
      (lower_upper_integral_bounds (f := fun _ : ℝ => c) (a := a) (b := b)
        (m := c) (M := c) hab
        (by intro x hx; simp)
        (by intro x hx; simp))
  have hupper_le_lower :
      upperDarbouxIntegral (fun _ : ℝ => c) a b ≤
        lowerDarbouxIntegral (fun _ : ℝ => c) a b := by
    exact le_trans hbounds.2.2 hbounds.1
  have heq :
      lowerDarbouxIntegral (fun _ : ℝ => c) a b =
        upperDarbouxIntegral (fun _ : ℝ => c) a b := by
    exact le_antisymm hbounds.2.1 hupper_le_lower
  have hlower_eq :
      lowerDarbouxIntegral (fun _ : ℝ => c) a b = c * (b - a) := by
    apply le_antisymm
    · exact le_trans hbounds.2.1 hbounds.2.2
    · exact hbounds.1
  refine ⟨?hf, ?hIntegral⟩
  · refine ⟨?hbound, heq⟩
    refine ⟨|c|, ?_⟩
    intro x hx
    simp
  · simpa [riemannIntegral] using hlower_eq

/-- A bounded function is Riemann integrable if partitions make the difference between its upper and lower sums arbitrarily small. -/
lemma riemannIntegrable_of_upper_lower_gap {f : ℝ → ℝ} {a b : ℝ}
    (hbound : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (hgap : ∀ ε > 0, ∃ P : IntervalPartition a b,
      upperDarbouxSum f P - lowerDarbouxSum f P < ε) :
    RiemannIntegrableOn f a b := by
  classical
  rcases hbound with ⟨B, hB⟩
  have hmin : ∀ x ∈ Set.Icc a b, -B ≤ f x := by
    intro x hx
    exact (abs_le.mp (hB x hx)).1
  have hmax : ∀ x ∈ Set.Icc a b, f x ≤ B := by
    intro x hx
    exact (abs_le.mp (hB x hx)).2
  obtain ⟨P0, _⟩ := hgap 1 (by linarith)
  have hab : a ≤ b := by
    have hmono : Monotone P0.points := P0.mono.monotone
    have h0 : P0.points 0 ≤ P0.points (Fin.last P0.n) := hmono (Fin.zero_le _)
    simpa [P0.left_eq, P0.right_eq, Fin.last] using h0
  have hsum_bounds (P : IntervalPartition a b) :
      -B * (b - a) ≤ lowerDarbouxSum f P ∧
        lowerDarbouxSum f P ≤ upperDarbouxSum f P ∧
        upperDarbouxSum f P ≤ B * (b - a) := by
    simpa using
      (lower_upper_sum_bounds (f := f) (a := a) (b := b) (m := -B) (M := B) hmin hmax P)
  have hBddAbove :
      BddAbove (Set.range (fun P : IntervalPartition a b => lowerDarbouxSum f P)) := by
    refine ⟨B * (b - a), ?_⟩
    intro y hy
    rcases hy with ⟨P, rfl⟩
    have hsum := hsum_bounds P
    exact le_trans hsum.2.1 hsum.2.2
  have hBddBelow :
      BddBelow (Set.range (fun P : IntervalPartition a b => upperDarbouxSum f P)) := by
    refine ⟨-B * (b - a), ?_⟩
    intro y hy
    rcases hy with ⟨P, rfl⟩
    have hsum := hsum_bounds P
    exact le_trans hsum.1 hsum.2.1
  have hmid : lowerDarbouxIntegral f a b ≤ upperDarbouxIntegral f a b := by
    have h :=
      lower_upper_integral_bounds (f := f) (a := a) (b := b) (m := -B) (M := B) hab hmin hmax
    exact h.2.1
  have hupper_le_lower : upperDarbouxIntegral f a b ≤ lowerDarbouxIntegral f a b := by
    by_contra hlt
    have hgt : lowerDarbouxIntegral f a b < upperDarbouxIntegral f a b := lt_of_not_ge hlt
    set ε : ℝ := upperDarbouxIntegral f a b - lowerDarbouxIntegral f a b
    have hεpos : 0 < ε := by
      have : 0 < upperDarbouxIntegral f a b - lowerDarbouxIntegral f a b := sub_pos.mpr hgt
      simpa [ε] using this
    obtain ⟨P, hPgap⟩ := hgap ε hεpos
    have hupper_le_sum :
        upperDarbouxIntegral f a b ≤ upperDarbouxSum f P := by
      have hmem :
          upperDarbouxSum f P ∈
            Set.range (fun P : IntervalPartition a b => upperDarbouxSum f P) := ⟨P, rfl⟩
      have hinf :
          sInf (Set.range (fun P : IntervalPartition a b => upperDarbouxSum f P))
            ≤ upperDarbouxSum f P := by
        exact csInf_le hBddBelow hmem
      simpa [upperDarbouxIntegral] using hinf
    have hlower_le :
        lowerDarbouxSum f P ≤ lowerDarbouxIntegral f a b := by
      have hmem :
          lowerDarbouxSum f P ∈
            Set.range (fun P : IntervalPartition a b => lowerDarbouxSum f P) := ⟨P, rfl⟩
      have hsup :
          lowerDarbouxSum f P ≤
            sSup (Set.range (fun P : IntervalPartition a b => lowerDarbouxSum f P)) := by
        exact le_csSup hBddAbove hmem
      simpa [lowerDarbouxIntegral] using hsup
    have hcontr : ε ≤ upperDarbouxSum f P - lowerDarbouxSum f P := by
      have :
          upperDarbouxIntegral f a b - lowerDarbouxIntegral f a b ≤
            upperDarbouxSum f P - lowerDarbouxSum f P := by
        linarith [hupper_le_sum, hlower_le]
      simpa [ε] using this
    have hlt' : ε < ε := lt_of_le_of_lt hcontr hPgap
    exact (lt_irrefl _ hlt')
  have heq :
      lowerDarbouxIntegral f a b = upperDarbouxIntegral f a b := by
    exact le_antisymm hmid hupper_le_lower
  exact ⟨⟨B, hB⟩, heq⟩

/-- The lower Darboux integral is the supremum of the range of lower sums. -/
lemma lowerDarbouxIntegral_eq_sSup (f : ℝ → ℝ) (a b : ℝ) :
    lowerDarbouxIntegral f a b = sSup (Set.range (fun P : IntervalPartition a b => lowerDarbouxSum f P)) := rfl

/-- The upper Darboux integral is the infimum of the range of upper sums. -/
lemma upperDarbouxIntegral_eq_sInf (f : ℝ → ℝ) (a b : ℝ) :
    upperDarbouxIntegral f a b = sInf (Set.range (fun P : IntervalPartition a b => upperDarbouxSum f P)) := rfl

/-- Refinement is precisely inclusion between the sets of partition points. -/
lemma IntervalPartition.isRefinement_iff (P Q : IntervalPartition a b) :
    P.IsRefinement Q ↔ Set.range P.points ⊆ Set.range Q.points := Iff.rfl

/-- Membership in the set of Riemann integrable functions is the integrability predicate. -/
@[simp] lemma mem_riemannIntegrableFunctions (f : ℝ → ℝ) (a b : ℝ) :
    f ∈ riemannIntegrableFunctions a b ↔ RiemannIntegrableOn f a b := Iff.rfl

/-- The integral value is the lower Darboux integral, independently of its integrability witness. -/
lemma riemannIntegral_eq_lowerDarbouxIntegral (f : ℝ → ℝ) (a b : ℝ)
    (hf : RiemannIntegrableOn f a b) : riemannIntegral f a b hf = lowerDarbouxIntegral f a b := rfl

/-- Any partition of `[a, c]` admits a refinement that includes `b`. -/
lemma intervalPartition_refine_with_point {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (P : IntervalPartition a c) :
    ∃ Q : IntervalPartition a c,
      IntervalPartition.IsRefinement P Q ∧ b ∈ Set.range Q.points := by
  classical
  rcases intervalPartition_three_points (a := a) (b := b) (c := c) hab hbc with ⟨P0, hb⟩
  rcases intervalPartition_common_refinement (a := a) (b := c) P P0 with ⟨Q, hPQ, hP0Q⟩
  refine ⟨Q, hPQ, ?_⟩
  exact hP0Q hb

/-- A uniform partition of `[a, b]` with mesh smaller than `δ`. -/
lemma intervalPartition_small_delta {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∃ P : IntervalPartition a b, ∀ i : Fin P.n, P.delta i < δ := by
  classical
  have hbapos : 0 < b - a := sub_pos.mpr hab
  have hpos : 0 < δ / (b - a) := by
    exact div_pos hδ hbapos
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) hpos
  let N : ℕ := n + 1
  have hNpos : 0 < (N : ℝ) := by
    exact_mod_cast (Nat.succ_pos n)
  have hNne : (N : ℝ) ≠ 0 := by
    exact_mod_cast (show (N : ℕ) ≠ 0 by simp [N])
  have hstep_lt : (b - a) / (N : ℝ) < δ := by
    have hn' : 1 / (N : ℝ) < δ / (b - a) := by
      simpa [N] using hn
    have hmul := mul_lt_mul_of_pos_left hn' hbapos
    have hba_ne : (b - a) ≠ 0 := by linarith
    calc
      (b - a) / (N : ℝ) = (b - a) * (1 / (N : ℝ)) := by
        simp [div_eq_mul_inv, mul_comm]
      _ < (b - a) * (δ / (b - a)) := hmul
      _ = δ := by
        field_simp [hba_ne]
  let P : IntervalPartition a b :=
    { n := N
      points := fun i : Fin (N + 1) => a + (i : ℝ) * ((b - a) / (N : ℝ))
      mono := by
        refine (Fin.strictMono_iff_lt_succ (f := fun i : Fin (N + 1) =>
          a + (i : ℝ) * ((b - a) / (N : ℝ)))).2 ?_
        intro i
        have hi : (i : ℝ) < (i.succ : ℝ) := by
          exact_mod_cast (Fin.castSucc_lt_succ (i := i))
        have hstep_pos : 0 < (b - a) / (N : ℝ) := by
          exact div_pos hbapos hNpos
        have hmul :
            (i : ℝ) * ((b - a) / (N : ℝ)) <
              (i.succ : ℝ) * ((b - a) / (N : ℝ)) :=
          mul_lt_mul_of_pos_right hi hstep_pos
        simpa using (add_lt_add_left hmul a)
      left_eq := by
        simp
      right_eq := by
        calc
          a + (N : ℝ) * ((b - a) / (N : ℝ)) = a + (b - a) := by
            simp [div_eq_mul_inv, hNne, mul_left_comm]
          _ = b := by ring }
  have hdelta : ∀ i : Fin P.n, P.delta i = (b - a) / (N : ℝ) := by
    intro i
    have :
        a + ((i : ℝ) + 1) * ((b - a) / (N : ℝ)) -
          (a + (i : ℝ) * ((b - a) / (N : ℝ)))
          = (b - a) / (N : ℝ) := by
      ring
    simpa [IntervalPartition.delta, P, Nat.cast_add, Nat.cast_one, add_comm, add_left_comm,
      add_assoc] using this
  refine ⟨P, ?_⟩
  intro i
  simpa [hdelta i] using hstep_lt

/-- Restrict lower/upper Darboux integrals to partitions containing a point. -/
lemma darbouxIntegral_restrict_to_partitions_with_point {a b c : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hbc : b < c)
    (hbound : ∃ M : ℝ, ∀ x ∈ Set.Icc a c, |f x| ≤ M) :
    lowerDarbouxIntegral f a c =
        sSup (Set.range (fun P :
          {P : IntervalPartition a c // b ∈ Set.range P.points} =>
            lowerDarbouxSum f P.1)) ∧
      upperDarbouxIntegral f a c =
        sInf (Set.range (fun P :
          {P : IntervalPartition a c // b ∈ Set.range P.points} =>
            upperDarbouxSum f P.1)) := by
  classical
  rcases hbound with ⟨M, hM⟩
  have hbound' : ∃ M : ℝ, ∀ x ∈ Set.Icc a c, |f x| ≤ M := ⟨M, hM⟩
  have hmin : ∀ x ∈ Set.Icc a c, -M ≤ f x := by
    intro x hx
    exact (abs_le.mp (hM x hx)).1
  have hmax : ∀ x ∈ Set.Icc a c, f x ≤ M := by
    intro x hx
    exact (abs_le.mp (hM x hx)).2
  have hac : a ≤ c := le_trans (le_of_lt hab) (le_of_lt hbc)
  let S : Set ℝ := Set.range (fun P : IntervalPartition a c => lowerDarbouxSum f P)
  let S' : Set ℝ := Set.range (fun P :
      {P : IntervalPartition a c // b ∈ Set.range P.points} =>
        lowerDarbouxSum f P.1)
  let T : Set ℝ := Set.range (fun P : IntervalPartition a c => upperDarbouxSum f P)
  let T' : Set ℝ := Set.range (fun P :
      {P : IntervalPartition a c // b ∈ Set.range P.points} =>
        upperDarbouxSum f P.1)
  have hS_bdd : BddAbove S := by
    refine ⟨M * (c - a), ?_⟩
    intro y hy
    rcases hy with ⟨P, rfl⟩
    have hsum :=
      lower_upper_sum_bounds (f := f) (a := a) (b := c) (m := -M) (M := M) hmin hmax P
    exact le_trans hsum.2.1 hsum.2.2
  have hS'_bdd : BddAbove S' := by
    refine ⟨M * (c - a), ?_⟩
    intro y hy
    rcases hy with ⟨P, rfl⟩
    have hsum :=
      lower_upper_sum_bounds (f := f) (a := a) (b := c) (m := -M) (M := M) hmin hmax P.1
    exact le_trans hsum.2.1 hsum.2.2
  have hT_bdd : BddBelow T := by
    refine ⟨(-M) * (c - a), ?_⟩
    intro y hy
    rcases hy with ⟨P, rfl⟩
    have hsum :=
      lower_upper_sum_bounds (f := f) (a := a) (b := c) (m := -M) (M := M) hmin hmax P
    exact le_trans hsum.1 hsum.2.1
  have hT'_bdd : BddBelow T' := by
    refine ⟨(-M) * (c - a), ?_⟩
    intro y hy
    rcases hy with ⟨P, rfl⟩
    have hsum :=
      lower_upper_sum_bounds (f := f) (a := a) (b := c) (m := -M) (M := M) hmin hmax P.1
    exact le_trans hsum.1 hsum.2.1
  have hS_nonempty : S.Nonempty := by
    obtain ⟨P0⟩ := intervalPartition_nonempty (a := a) (b := c) hac
    refine ⟨lowerDarbouxSum f P0, ?_⟩
    exact ⟨P0, rfl⟩
  have hT_nonempty : T.Nonempty := by
    obtain ⟨P0⟩ := intervalPartition_nonempty (a := a) (b := c) hac
    refine ⟨upperDarbouxSum f P0, ?_⟩
    exact ⟨P0, rfl⟩
  have hS'_nonempty : S'.Nonempty := by
    rcases intervalPartition_three_points (a := a) (b := b) (c := c) hab hbc with ⟨P0, hbP0⟩
    refine ⟨lowerDarbouxSum f P0, ?_⟩
    exact ⟨⟨P0, hbP0⟩, rfl⟩
  have hT'_nonempty : T'.Nonempty := by
    rcases intervalPartition_three_points (a := a) (b := b) (c := c) hab hbc with ⟨P0, hbP0⟩
    refine ⟨upperDarbouxSum f P0, ?_⟩
    exact ⟨⟨P0, hbP0⟩, rfl⟩
  have hS'_subset : S' ⊆ S := by
    intro y hy
    rcases hy with ⟨P, rfl⟩
    exact ⟨P.1, rfl⟩
  have hT'_subset : T' ⊆ T := by
    intro y hy
    rcases hy with ⟨P, rfl⟩
    exact ⟨P.1, rfl⟩
  have hS_le : sSup S ≤ sSup S' := by
    refine csSup_le hS_nonempty ?_
    intro y hy
    rcases hy with ⟨P, rfl⟩
    rcases intervalPartition_refine_with_point (a := a) (b := b) (c := c) hab hbc P with
      ⟨Q, hPQ, hbQ⟩
    have hle := (lower_upper_sum_refinement (f := f) (a := a) (b := c) hbound' hPQ).1
    have hmem : lowerDarbouxSum f Q ∈ S' := by
      exact ⟨⟨Q, hbQ⟩, rfl⟩
    exact le_trans hle (le_csSup hS'_bdd hmem)
  have hS_ge : sSup S' ≤ sSup S :=
    csSup_le_csSup hS_bdd hS'_nonempty hS'_subset
  have hT_le : sInf T ≤ sInf T' :=
    csInf_le_csInf hT_bdd hT'_nonempty hT'_subset
  have hT_ge : sInf T' ≤ sInf T := by
    refine le_csInf hT_nonempty ?_
    intro y hy
    rcases hy with ⟨P, rfl⟩
    rcases intervalPartition_refine_with_point (a := a) (b := b) (c := c) hab hbc P with
      ⟨Q, hPQ, hbQ⟩
    have hle := (lower_upper_sum_refinement (f := f) (a := a) (b := c) hbound' hPQ).2
    have hmem : upperDarbouxSum f Q ∈ T' := by
      exact ⟨⟨Q, hbQ⟩, rfl⟩
    exact le_trans (csInf_le hT'_bdd hmem) hle
  refine ⟨?_, ?_⟩
  · have hSupEq : sSup S = sSup S' := le_antisymm hS_le hS_ge
    simpa [lowerDarbouxIntegral, S] using hSupEq
  · have hInfEq : sInf T = sInf T' := le_antisymm hT_le hT_ge
    simpa [upperDarbouxIntegral, T] using hInfEq

/-- Split a partition that contains `b` into left/right partitions. -/
lemma intervalPartition_split_at_point {a b c : ℝ} {f : ℝ → ℝ}
    (P : IntervalPartition a c) (hb : b ∈ Set.range P.points) :
    ∃ P1 : IntervalPartition a b, ∃ P2 : IntervalPartition b c,
      lowerDarbouxSum f P = lowerDarbouxSum f P1 + lowerDarbouxSum f P2 ∧
      upperDarbouxSum f P = upperDarbouxSum f P1 + upperDarbouxSum f P2 := by
  classical
  rcases hb with ⟨k, hk⟩
  let n1 : ℕ := k.val
  have hk_le : n1 ≤ P.n := Nat.le_of_lt_succ k.isLt
  let n2 : ℕ := P.n - n1
  have hcast1 : n1 + 1 ≤ P.n + 1 := Nat.succ_le_succ hk_le
  let points1 : Fin (n1 + 1) → ℝ := fun i => P.points (Fin.castLE hcast1 i)
  have hmono1 : StrictMono points1 := P.mono.comp (Fin.strictMono_castLE hcast1)
  have hleft1 : points1 0 = a := by
    have : (Fin.castLE hcast1 (0 : Fin (n1 + 1)) : Fin (P.n + 1)) = 0 := by
      apply Fin.ext
      simp
    simp [points1, this, P.left_eq]
  have hright1 : points1 ⟨n1, Nat.lt_succ_self n1⟩ = b := by
    have : (Fin.castLE hcast1 ⟨n1, Nat.lt_succ_self n1⟩ : Fin (P.n + 1)) = k := by
      apply Fin.ext
      simp [n1]
    simp [points1, this, hk]
  let P1 : IntervalPartition a b :=
    { n := n1
      points := points1
      mono := hmono1
      left_eq := hleft1
      right_eq := hright1 }
  have hcast2 : n2 + 1 + n1 = P.n + 1 := by
    dsimp [n2, n1]
    omega
  let points2 : Fin (n2 + 1) → ℝ :=
    fun i => P.points (Fin.cast hcast2 (Fin.addNat i n1))
  have hmono2 : StrictMono points2 := by
    have hmono_add : StrictMono (fun i : Fin (n2 + 1) => Fin.addNat i n1) :=
      Fin.strictMono_addNat n1
    have hmono_cast : StrictMono (fun i : Fin (n2 + 1 + n1) => Fin.cast hcast2 i) :=
      Fin.cast_strictMono hcast2
    exact P.mono.comp (hmono_cast.comp hmono_add)
  have hleft2 : points2 0 = b := by
    have : (Fin.cast hcast2 (Fin.addNat (0 : Fin (n2 + 1)) n1) : Fin (P.n + 1)) = k := by
      apply Fin.ext
      simp [n1]
    simp [points2, this, hk]
  have hright2 : points2 ⟨n2, Nat.lt_succ_self n2⟩ = c := by
    have hsum : n2 + n1 = P.n := by
      dsimp [n2, n1]
      exact Nat.sub_add_cancel hk_le
    have hcast_last : (Fin.cast hcast2 (Fin.addNat ⟨n2, Nat.lt_succ_self n2⟩ n1) :
        Fin (P.n + 1)) = ⟨P.n, Nat.lt_succ_self P.n⟩ := by
      apply Fin.ext
      simp [hsum, n1]
    simp [points2, P.right_eq, hsum]
  let P2 : IntervalPartition b c :=
    { n := n2
      points := points2
      mono := hmono2
      left_eq := hleft2
      right_eq := hright2 }
  refine ⟨P1, P2, ?_⟩
  have hsum_n2n1 : n2 + n1 = P.n := by
    dsimp [n2, n1]
    exact Nat.sub_add_cancel hk_le
  have hsum_n1n2 : n1 + n2 = P.n := by
    simpa [Nat.add_comm] using hsum_n2n1
  have hcast_castSucc (i : Fin n1) :
      (Fin.castLE hcast1 (Fin.castSucc i) : Fin (P.n + 1)) =
        Fin.castSucc (Fin.castLE hk_le i) := by
    apply Fin.ext
    simp
  have hcast_succ (i : Fin n1) :
      (Fin.castLE hcast1 i.succ : Fin (P.n + 1)) =
        (Fin.castLE hk_le i).succ := by
    apply Fin.ext
    simp
  have htag1 (i : Fin n1) :
      lowerTag f P1 i = lowerTag f P (Fin.castLE hk_le i) := by
    simp [lowerTag, P1, points1, hcast_castSucc, hcast_succ]
  have hdelta1 (i : Fin n1) :
      P1.delta i = P.delta (Fin.castLE hk_le i) := by
    simp [IntervalPartition.delta, P1, points1, hcast_castSucc, hcast_succ]
  have htag1_upper (i : Fin n1) :
      upperTag f P1 i = upperTag f P (Fin.castLE hk_le i) := by
    simp [upperTag, P1, points1, hcast_castSucc, hcast_succ]
  have hdelta1_upper (i : Fin n1) :
      P1.delta i = P.delta (Fin.castLE hk_le i) := by
    simp [IntervalPartition.delta, P1, points1, hcast_castSucc, hcast_succ]
  have hindex2 (i : Fin n2) : i.val + n1 < P.n := by
    have hi : i.val < n2 := i.isLt
    have hi' : i.val + n1 < n2 + n1 := Nat.add_lt_add_right hi n1
    simpa [hsum_n2n1] using hi'
  have hindex2_val (i : Fin n2) : i.val + n1 < P.n + 1 := by
    exact Nat.lt_succ_of_lt (hindex2 i)
  have hindex2_succ (i : Fin n2) : i.val + n1 + 1 < P.n + 1 := by
    exact Nat.succ_lt_succ (hindex2 i)
  have hpoints2_castSucc (i : Fin n2) :
      (Fin.cast hcast2 (Fin.addNat (Fin.castSucc i) n1) : Fin (P.n + 1)) =
        ⟨i.val + n1, hindex2_val i⟩ := by
    apply Fin.ext
    simp
  have hpoints2_succ (i : Fin n2) :
      (Fin.cast hcast2 (Fin.addNat i.succ n1) : Fin (P.n + 1)) =
        ⟨i.val + n1 + 1, hindex2_succ i⟩ := by
    apply Fin.ext
    simp [Nat.add_assoc, Nat.add_comm]
  have htag2 (i : Fin n2) :
      lowerTag f P2 i = lowerTag f P ⟨i.val + n1, hindex2 i⟩ := by
    simp [lowerTag, P2, points2, hpoints2_castSucc, hpoints2_succ]
  have hdelta2 (i : Fin n2) :
      P2.delta i = P.delta ⟨i.val + n1, hindex2 i⟩ := by
    simp [IntervalPartition.delta, P2, points2, hpoints2_castSucc, hpoints2_succ]
  have htag2_upper (i : Fin n2) :
      upperTag f P2 i = upperTag f P ⟨i.val + n1, hindex2 i⟩ := by
    simp [upperTag, P2, points2, hpoints2_castSucc, hpoints2_succ]
  have hdelta2_upper (i : Fin n2) :
      P2.delta i = P.delta ⟨i.val + n1, hindex2 i⟩ := by
    simp [IntervalPartition.delta, P2, points2, hpoints2_castSucc, hpoints2_succ]
  have hsum_lower :
      lowerDarbouxSum f P =
        lowerDarbouxSum f P1 + lowerDarbouxSum f P2 := by
    classical
    let F : ℕ → ℝ := fun i =>
      if h : i < P.n then lowerTag f P ⟨i, h⟩ * P.delta ⟨i, h⟩ else 0
    have hsumP :
        lowerDarbouxSum f P = ∑ i ∈ Finset.range P.n, F i := by
      have hsum' : lowerDarbouxSum f P = ∑ i : Fin P.n, F i := by
        unfold lowerDarbouxSum
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hiP : (i : ℕ) < P.n := i.isLt
        simp [F, hiP]
      have hsum := (Fin.sum_univ_eq_sum_range (f := F) (n := P.n))
      exact Eq.trans hsum' hsum
    have hsumP1 :
        lowerDarbouxSum f P1 = ∑ i ∈ Finset.range n1, F i := by
      have hsum' : lowerDarbouxSum f P1 = ∑ i : Fin n1, F i := by
        unfold lowerDarbouxSum
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hiP : (i : ℕ) < P.n := lt_of_lt_of_le i.isLt hk_le
        have hcast : (Fin.castLE hk_le i : Fin P.n) = ⟨i, hiP⟩ := by
          rfl
        simp [F, hiP, htag1, hdelta1, hcast]
      have hsum := (Fin.sum_univ_eq_sum_range (f := F) (n := n1))
      exact Eq.trans hsum' hsum
    have hsumP2 :
        lowerDarbouxSum f P2 = ∑ i ∈ Finset.range n2, F (i + n1) := by
      have hsum' : lowerDarbouxSum f P2 = ∑ i : Fin n2, F (i + n1) := by
        unfold lowerDarbouxSum
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hiP : (i : ℕ) + n1 < P.n := by
          have hi'' : (i : ℕ) + n1 < n2 + n1 := Nat.add_lt_add_right i.isLt n1
          simpa [hsum_n2n1] using hi''
        have hcast : (⟨(i : ℕ) + n1, hiP⟩ : Fin P.n) = ⟨(i : ℕ) + n1, hiP⟩ := rfl
        have htag2' :
            lowerTag f P2 i = lowerTag f P ⟨(i : ℕ) + n1, hiP⟩ := by
          simpa using (htag2 i)
        have hdelta2' :
            P2.delta i = P.delta ⟨(i : ℕ) + n1, hiP⟩ := by
          simpa using (hdelta2 i)
        have hF : F ((i : ℕ) + n1) =
            lowerTag f P ⟨(i : ℕ) + n1, hiP⟩ * P.delta ⟨(i : ℕ) + n1, hiP⟩ := by
          simp [F, hiP]
        simp [hF, htag2', hdelta2']
      have hsum := (Fin.sum_univ_eq_sum_range (f := fun i => F (i + n1)) (n := n2))
      exact Eq.trans hsum' hsum
    have hsplit :
        (∑ i ∈ Finset.range n1, F i) +
            ∑ i ∈ Finset.Ico n1 P.n, F i =
          ∑ i ∈ Finset.range P.n, F i := by
      exact Finset.sum_range_add_sum_Ico F hk_le
    have hsplit' :
        ∑ i ∈ Finset.range P.n, F i =
            (∑ i ∈ Finset.range n1, F i) +
            ∑ i ∈ Finset.Ico n1 P.n, F i := by
      simpa using hsplit.symm
    have hIco :
        ∑ i ∈ Finset.Ico n1 P.n, F i =
          ∑ i ∈ Finset.range n2, F (i + n1) := by
      have hshift :=
        (Finset.sum_Ico_add (f := F) (a := 0) (b := n2) (c := n1))
      have hshift' :
          ∑ x ∈ Finset.Ico n1 P.n, F x =
            ∑ x ∈ Finset.Ico 0 n2, F (n1 + x) := by
        simpa [hsum_n1n2, Nat.add_comm] using hshift.symm
      simpa [Nat.add_comm] using hshift'
    calc
      lowerDarbouxSum f P =
          ∑ i ∈ Finset.range P.n, F i := hsumP
      _ =
          (∑ i ∈ Finset.range n1, F i) +
            ∑ i ∈ Finset.Ico n1 P.n, F i := hsplit'
      _ =
          (∑ i ∈ Finset.range n1, F i) +
            ∑ i ∈ Finset.range n2, F (i + n1) := by
            simp [hIco]
      _ =
          lowerDarbouxSum f P1 + lowerDarbouxSum f P2 := by
            simp [hsumP1.symm, hsumP2.symm]
  have hsum_upper :
      upperDarbouxSum f P =
        upperDarbouxSum f P1 + upperDarbouxSum f P2 := by
    classical
    let F : ℕ → ℝ := fun i =>
      if h : i < P.n then upperTag f P ⟨i, h⟩ * P.delta ⟨i, h⟩ else 0
    have hsumP :
        upperDarbouxSum f P = ∑ i ∈ Finset.range P.n, F i := by
      have hsum' : upperDarbouxSum f P = ∑ i : Fin P.n, F i := by
        unfold upperDarbouxSum
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hiP : (i : ℕ) < P.n := i.isLt
        simp [F, hiP]
      have hsum := (Fin.sum_univ_eq_sum_range (f := F) (n := P.n))
      exact Eq.trans hsum' hsum
    have hsumP1 :
        upperDarbouxSum f P1 = ∑ i ∈ Finset.range n1, F i := by
      have hsum' : upperDarbouxSum f P1 = ∑ i : Fin n1, F i := by
        unfold upperDarbouxSum
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hiP : (i : ℕ) < P.n := lt_of_lt_of_le i.isLt hk_le
        have hcast : (Fin.castLE hk_le i : Fin P.n) = ⟨i, hiP⟩ := by
          rfl
        simp [F, hiP, htag1_upper, hdelta1_upper, hcast]
      have hsum := (Fin.sum_univ_eq_sum_range (f := F) (n := n1))
      exact Eq.trans hsum' hsum
    have hsumP2 :
        upperDarbouxSum f P2 = ∑ i ∈ Finset.range n2, F (i + n1) := by
      have hsum' : upperDarbouxSum f P2 = ∑ i : Fin n2, F (i + n1) := by
        unfold upperDarbouxSum
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hiP : (i : ℕ) + n1 < P.n := by
          have hi'' : (i : ℕ) + n1 < n2 + n1 := Nat.add_lt_add_right i.isLt n1
          simpa [hsum_n2n1] using hi''
        have hcast : (⟨(i : ℕ) + n1, hiP⟩ : Fin P.n) = ⟨(i : ℕ) + n1, hiP⟩ := rfl
        have htag2' :
            upperTag f P2 i = upperTag f P ⟨(i : ℕ) + n1, hiP⟩ := by
          simpa using (htag2_upper i)
        have hdelta2' :
            P2.delta i = P.delta ⟨(i : ℕ) + n1, hiP⟩ := by
          simpa using (hdelta2_upper i)
        have hF : F ((i : ℕ) + n1) =
            upperTag f P ⟨(i : ℕ) + n1, hiP⟩ * P.delta ⟨(i : ℕ) + n1, hiP⟩ := by
          simp [F, hiP]
        simp [hF, htag2', hdelta2']
      have hsum := (Fin.sum_univ_eq_sum_range (f := fun i => F (i + n1)) (n := n2))
      exact Eq.trans hsum' hsum
    have hsplit :
        (∑ i ∈ Finset.range n1, F i) +
            ∑ i ∈ Finset.Ico n1 P.n, F i =
          ∑ i ∈ Finset.range P.n, F i := by
      exact Finset.sum_range_add_sum_Ico F hk_le
    have hsplit' :
        ∑ i ∈ Finset.range P.n, F i =
            (∑ i ∈ Finset.range n1, F i) +
            ∑ i ∈ Finset.Ico n1 P.n, F i := by
      simpa using hsplit.symm
    have hIco :
        ∑ i ∈ Finset.Ico n1 P.n, F i =
          ∑ i ∈ Finset.range n2, F (i + n1) := by
      have hshift :=
        (Finset.sum_Ico_add (f := F) (a := 0) (b := n2) (c := n1))
      have hshift' :
          ∑ x ∈ Finset.Ico n1 P.n, F x =
            ∑ x ∈ Finset.Ico 0 n2, F (n1 + x) := by
        simpa [hsum_n1n2, Nat.add_comm] using hshift.symm
      simpa [Nat.add_comm] using hshift'
    calc
      upperDarbouxSum f P =
          ∑ i ∈ Finset.range P.n, F i := hsumP
      _ =
          (∑ i ∈ Finset.range n1, F i) +
            ∑ i ∈ Finset.Ico n1 P.n, F i := hsplit'
      _ =
          (∑ i ∈ Finset.range n1, F i) +
            ∑ i ∈ Finset.range n2, F (i + n1) := by
            simp [hIco]
      _ =
          upperDarbouxSum f P1 + upperDarbouxSum f P2 := by
            simp [hsumP1.symm, hsumP2.symm]
  exact ⟨hsum_lower, hsum_upper⟩

/-- Append a left/right partition into a partition of `[a, c]`. -/
lemma intervalPartition_append {a b c : ℝ} {f : ℝ → ℝ}
    (P1 : IntervalPartition a b) (P2 : IntervalPartition b c) :
    ∃ P : IntervalPartition a c, b ∈ Set.range P.points ∧
      lowerDarbouxSum f P = lowerDarbouxSum f P1 + lowerDarbouxSum f P2 ∧
      upperDarbouxSum f P = upperDarbouxSum f P1 + upperDarbouxSum f P2 := by
  classical
  let n1 : ℕ := P1.n
  let n2 : ℕ := P2.n
  let points : Fin (n1 + n2 + 1) → ℝ := fun i =>
    if h : (i : ℕ) ≤ n1 then
      P1.points ⟨i, Nat.lt_succ_of_le h⟩
    else
      P2.points ⟨i - n1, by
        have hi' : n1 < i.val := Nat.lt_of_not_ge h
        have hi'' : i.val ≤ n1 + n2 := Nat.le_of_lt_succ i.isLt
        have hi : i.val - n1 ≤ n2 := by
          omega
        exact Nat.lt_succ_of_le hi⟩
  have hmono : StrictMono points := by
    refine (Fin.strictMono_iff_lt_succ (f := points)).2 ?_
    intro i
    by_cases hlt : (i : ℕ) < n1
    · have hi_le : (i : ℕ) ≤ n1 := le_of_lt hlt
      have hisucc_le : (i.succ : ℕ) ≤ n1 := Nat.succ_le_of_lt hlt
      have hisucc_le' : (i : ℕ) + 1 ≤ n1 := by
        simpa using hisucc_le
      have hidx :
          (⟨i.val, Nat.lt_succ_of_le hi_le⟩ : Fin (n1 + 1)) <
            ⟨i.val + 1, Nat.succ_lt_succ hlt⟩ :=
        (Fin.lt_def).2 (Nat.lt_succ_self i.val)
      have hleft : points i.castSucc = P1.points ⟨i.val, Nat.lt_succ_of_le hi_le⟩ := by
        simp [points, hi_le]
      have hright : points i.succ = P1.points ⟨i.val + 1, Nat.succ_lt_succ hlt⟩ := by
        simp [points, hisucc_le']
      simpa [hleft, hright] using P1.mono hidx
    · have hge : n1 ≤ (i : ℕ) := le_of_not_gt hlt
      by_cases hEq : (i : ℕ) = n1
      · have hsucc_not_le : ¬ (i.succ : ℕ) ≤ n1 := by
          exact not_le_of_gt (by simp [hEq])
        have hpos : (i.succ : ℕ) - n1 = 1 := by
          simp [hEq]
        have hlt' : n1 < n1 + n2 := by
          simpa [hEq] using i.isLt
        have hposn2 : 0 < n2 := by
          omega
        have h1 : (1 : ℕ) ≤ n2 := Nat.succ_le_iff.mpr hposn2
        have hmono2' := (Fin.strictMono_iff_lt_succ (f := P2.points)).1 P2.mono
        have hmono2 : P2.points 0 < P2.points ⟨1, Nat.lt_succ_of_le h1⟩ := by
          simpa using hmono2' ⟨0, hposn2⟩
        have hleft2 : P2.points 0 = b := P2.left_eq
        have hright2 :
            points i.succ = P2.points ⟨1, by
              exact Nat.lt_succ_of_le h1⟩ := by
          have hsucc_not_le' : ¬ (i : ℕ) + 1 ≤ n1 := by
            simpa using hsucc_not_le
          have hpos' : (i : ℕ) + 1 - n1 = 1 := by
            simpa using hpos
          simp [points, hsucc_not_le', hpos']
        have hleft1 : points i.castSucc = b := by
          have hi_le' : (i : ℕ) ≤ n1 := by
            simp [hEq]
          have hpoints : points i.castSucc = P1.points ⟨n1, Nat.lt_succ_self n1⟩ := by
            simp [points, hEq]
          simpa [hpoints] using P1.right_eq
        have hgt : points i.castSucc < points i.succ := by
          simpa [hleft1, hleft2, hright2] using hmono2
        simpa using hgt
      · have hgt : n1 < (i : ℕ) := lt_of_le_of_ne hge (Ne.symm hEq)
        have hnot_le : ¬ (i : ℕ) ≤ n1 := not_le_of_gt hgt
        have hsucc_not_le : ¬ (i.succ : ℕ) ≤ n1 := by
          exact not_le_of_gt (lt_trans hgt (Nat.lt_succ_self i.val))
        have hsucc_not_le' : ¬ (i : ℕ) + 1 ≤ n1 := by
          simpa using hsucc_not_le
        have hidx :
            (⟨i.val - n1, by
              have h1 : i.val - n1 ≤ n2 := by omega
              exact Nat.lt_succ_of_le h1⟩ : Fin (n2 + 1)) <
              ⟨i.val + 1 - n1, by
                have h1 : i.val + 1 - n1 ≤ n2 := by omega
                exact Nat.lt_succ_of_le h1⟩ :=
          by
            have hlt' : i.val - n1 < i.val + 1 - n1 := by
              apply Nat.sub_lt_sub_right (c := n1) (a := i.val) (b := i.val + 1)
              · exact le_of_lt hgt
              · exact Nat.lt_succ_self i.val
            exact (Fin.lt_def).2 hlt'
        have hgt' : points i.castSucc < points i.succ := by
          have hmono2 := P2.mono hidx
          simpa [points, hnot_le, hsucc_not_le'] using hmono2
        simpa using hgt'
  have hleft : points 0 = a := by
    have h0 : (0 : ℕ) ≤ n1 := Nat.zero_le n1
    simp [points, h0, P1.left_eq]
  have hright : points ⟨n1 + n2, Nat.lt_succ_self _⟩ = c := by
    by_cases h2 : n2 = 0
    · have hbc' : b = c := by
        have hright' : P2.points 0 = c := by simpa [n2, h2] using P2.right_eq
        calc
          b = P2.points 0 := by simpa using P2.left_eq.symm
          _ = c := hright'
      have hle : (n1 + n2 : ℕ) ≤ n1 := by simp [h2]
      have hpoints : points ⟨n1 + n2, Nat.lt_succ_self _⟩ =
          P1.points ⟨n1, Nat.lt_succ_self n1⟩ := by
        simp [points, h2]
      calc
        points ⟨n1 + n2, Nat.lt_succ_self _⟩ = P1.points ⟨n1, by
            exact Nat.lt_succ_self n1⟩ := hpoints
        _ = b := P1.right_eq
        _ = c := hbc'
    · have hnot_le : ¬ (n1 + n2 : ℕ) ≤ n1 := by
        have hpos : 0 < n2 := Nat.pos_of_ne_zero h2
        exact not_le_of_gt (Nat.lt_add_of_pos_right (n := n1) hpos)
      have hsub : (n1 + n2 : ℕ) - n1 = n2 := by
        exact Nat.add_sub_cancel_left n1 n2
      have hpoints : points ⟨n1 + n2, Nat.lt_succ_self _⟩ =
          P2.points ⟨n2, Nat.lt_succ_self n2⟩ := by
        simp [points, hnot_le, hsub]
      simpa [hsub] using (Eq.trans hpoints P2.right_eq)
  let P : IntervalPartition a c :=
    { n := n1 + n2
      points := points
      mono := hmono
      left_eq := hleft
      right_eq := hright }
  have hbP : b ∈ Set.range P.points := by
    refine ⟨⟨n1, Nat.lt_succ_of_le (Nat.le_add_right n1 n2)⟩, ?_⟩
    have hle : (n1 : ℕ) ≤ n1 := le_rfl
    have hpoints : points ⟨n1, Nat.lt_succ_of_le (Nat.le_add_right n1 n2)⟩ =
        P1.points ⟨n1, Nat.lt_succ_self n1⟩ := by
      simp [points]
    calc
      P.points ⟨n1, Nat.lt_succ_of_le (Nat.le_add_right n1 n2)⟩ =
          points ⟨n1, Nat.lt_succ_of_le (Nat.le_add_right n1 n2)⟩ := rfl
      _ = P1.points ⟨n1, Nat.lt_succ_self n1⟩ := hpoints
      _ = b := P1.right_eq
  have hcast1 : n1 + 1 ≤ n1 + n2 + 1 :=
    Nat.succ_le_succ (Nat.le_add_right n1 n2)
  have htag1 (i : Fin n1) :
      lowerTag f P1 i = lowerTag f P (Fin.castLE (Nat.le_add_right n1 n2) i) := by
    cases i with
    | mk i hi =>
        have hi_le : i ≤ n1 := le_of_lt hi
        have hisucc_le : i + 1 ≤ n1 := Nat.succ_le_iff.mpr hi
        simp [lowerTag, P, points, hi_le, hisucc_le]
  have hdelta1 (i : Fin n1) :
      P1.delta i = P.delta (Fin.castLE (Nat.le_add_right n1 n2) i) := by
    cases i with
    | mk i hi =>
        have hi_le : i ≤ n1 := le_of_lt hi
        have hisucc_le : i + 1 ≤ n1 := Nat.succ_le_iff.mpr hi
        simp [IntervalPartition.delta, P, points, hi_le, hisucc_le]
  have htag2 (i : Fin n2) :
      lowerTag f P2 i = lowerTag f P ⟨i.val + n1, by
        have hi' : i.val + n1 < n2 + n1 := Nat.add_lt_add_right i.isLt n1
        dsimp [P]
        rw [Nat.add_comm n1 n2]
        exact hi'⟩ := by
    cases i with
    | mk i hi =>
        by_cases hzero : i = 0
        · subst hzero
          have hposn2 : 0 < n2 := by
            simpa using hi
          have hle : (n1 : ℕ) ≤ n1 := le_rfl
          have hnot_le : ¬ ((n1 + 1 : ℕ) ≤ n1) := by
            exact not_le_of_gt (Nat.lt_succ_self n1)
          have hright1 : P1.points ⟨n1, Nat.lt_succ_of_le hle⟩ = b := by
            simpa using P1.right_eq
          simp [lowerTag, P, points, hnot_le, hright1, P2.left_eq]
        · have hgt : ¬ ((i + n1 : ℕ) ≤ n1) := by
            have hi' : 0 < i := Nat.pos_of_ne_zero hzero
            have hlt : n1 < i + n1 := by
              simpa [Nat.add_comm] using (Nat.lt_add_of_pos_right (n := n1) hi')
            exact not_le_of_gt hlt
          have hgt' : ¬ ((i + n1 + 1 : ℕ) ≤ n1) := by
            have hlt' : n1 < i + n1 + 1 := by
              omega
            exact not_le_of_gt hlt'
          have hsub : i + n1 + 1 - n1 = i + 1 := by
            omega
          simp [lowerTag, P, points, hgt, hgt', hsub]
  have hdelta2 (i : Fin n2) :
      P2.delta i = P.delta ⟨i.val + n1, by
        have hi' : i.val + n1 < n2 + n1 := Nat.add_lt_add_right i.isLt n1
        dsimp [P]
        rw [Nat.add_comm n1 n2]
        exact hi'⟩ := by
    cases i with
    | mk i hi =>
        by_cases hzero : i = 0
        · subst hzero
          have hposn2 : 0 < n2 := by
            simpa using hi
          have hle : (n1 : ℕ) ≤ n1 := le_rfl
          have hnot_le : ¬ ((n1 + 1 : ℕ) ≤ n1) := by
            exact not_le_of_gt (Nat.lt_succ_self n1)
          have hright1 : P1.points ⟨n1, Nat.lt_succ_of_le hle⟩ = b := by
            simpa using P1.right_eq
          simp [IntervalPartition.delta, P, points, hnot_le, hright1, P2.left_eq]
        · have hgt : ¬ ((i + n1 : ℕ) ≤ n1) := by
            have hi' : 0 < i := Nat.pos_of_ne_zero hzero
            have hlt : n1 < i + n1 := by
              simpa [Nat.add_comm] using (Nat.lt_add_of_pos_right (n := n1) hi')
            exact not_le_of_gt hlt
          have hgt' : ¬ ((i + n1 + 1 : ℕ) ≤ n1) := by
            have hlt' : n1 < i + n1 + 1 := by
              omega
            exact not_le_of_gt hlt'
          have hsub : i + n1 + 1 - n1 = i + 1 := by
            omega
          simp [IntervalPartition.delta, P, points, hgt, hgt', hsub]
  have htag1_upper (i : Fin n1) :
      upperTag f P1 i = upperTag f P (Fin.castLE (Nat.le_add_right n1 n2) i) := by
    cases i with
    | mk i hi =>
        have hi_le : i ≤ n1 := le_of_lt hi
        have hisucc_le : i + 1 ≤ n1 := Nat.succ_le_iff.mpr hi
        simp [upperTag, P, points, hi_le, hisucc_le]
  have hdelta1_upper (i : Fin n1) :
      P1.delta i = P.delta (Fin.castLE (Nat.le_add_right n1 n2) i) := by
    simpa using hdelta1 i
  have htag2_upper (i : Fin n2) :
      upperTag f P2 i = upperTag f P ⟨i.val + n1, by
        have hi' : i.val + n1 < n2 + n1 := Nat.add_lt_add_right i.isLt n1
        dsimp [P]
        rw [Nat.add_comm n1 n2]
        exact hi'⟩ := by
    cases i with
    | mk i hi =>
        by_cases hzero : i = 0
        · subst hzero
          have hposn2 : 0 < n2 := by
            simpa using hi
          have hle : (n1 : ℕ) ≤ n1 := le_rfl
          have hnot_le : ¬ ((n1 + 1 : ℕ) ≤ n1) := by
            exact not_le_of_gt (Nat.lt_succ_self n1)
          have hright1 : P1.points ⟨n1, Nat.lt_succ_of_le hle⟩ = b := by
            simpa using P1.right_eq
          simp [upperTag, P, points, hnot_le, hright1, P2.left_eq]
        · have hgt : ¬ ((i + n1 : ℕ) ≤ n1) := by
            have hi' : 0 < i := Nat.pos_of_ne_zero hzero
            have hlt : n1 < i + n1 := by
              simpa [Nat.add_comm] using (Nat.lt_add_of_pos_right (n := n1) hi')
            exact not_le_of_gt hlt
          have hgt' : ¬ ((i + n1 + 1 : ℕ) ≤ n1) := by
            have hlt' : n1 < i + n1 + 1 := by
              omega
            exact not_le_of_gt hlt'
          have hsub : i + n1 + 1 - n1 = i + 1 := by
            omega
          simp [upperTag, P, points, hgt, hgt', hsub]
  have hdelta2_upper (i : Fin n2) :
      P2.delta i = P.delta ⟨i.val + n1, by
        have hi' : i.val + n1 < n2 + n1 := Nat.add_lt_add_right i.isLt n1
        dsimp [P]
        rw [Nat.add_comm n1 n2]
        exact hi'⟩ := by
    simpa using hdelta2 i
  have hsum_lower :
      lowerDarbouxSum f P = lowerDarbouxSum f P1 + lowerDarbouxSum f P2 := by
    classical
    let F : ℕ → ℝ := fun i =>
      if h : i < P.n then lowerTag f P ⟨i, h⟩ * P.delta ⟨i, h⟩ else 0
    have hsumP :
        lowerDarbouxSum f P = ∑ i ∈ Finset.range P.n, F i := by
      have hsum' : lowerDarbouxSum f P = ∑ i : Fin P.n, F i := by
        unfold lowerDarbouxSum
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hiP : (i : ℕ) < P.n := i.isLt
        simp [F, hiP]
      have hsum := (Fin.sum_univ_eq_sum_range (f := F) (n := P.n))
      exact Eq.trans hsum' hsum
    have hsumP1 :
        lowerDarbouxSum f P1 = ∑ i ∈ Finset.range n1, F i := by
      have hsum' : lowerDarbouxSum f P1 = ∑ i : Fin n1, F i := by
        unfold lowerDarbouxSum
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hiP : (i : ℕ) < P.n := by
          have hi'' : (i : ℕ) < n1 + n2 := Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
          simpa [P] using hi''
        have hcast : (Fin.castLE (Nat.le_add_right n1 n2) i : Fin P.n) = ⟨i, hiP⟩ := by
          rfl
        simp [F, hiP, htag1, hdelta1, hcast]
      have hsum := (Fin.sum_univ_eq_sum_range (f := F) (n := n1))
      exact Eq.trans hsum' hsum
    have hsumP2 :
        lowerDarbouxSum f P2 = ∑ i ∈ Finset.range n2, F (i + n1) := by
      have hsum' : lowerDarbouxSum f P2 = ∑ i : Fin n2, F (i + n1) := by
        unfold lowerDarbouxSum
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hiP : (i : ℕ) + n1 < P.n := by
          have hi'' : (i : ℕ) + n1 < n2 + n1 := Nat.add_lt_add_right i.isLt n1
          simpa [Nat.add_comm, P] using hi''
        have htag2' :
            lowerTag f P2 i = lowerTag f P ⟨(i : ℕ) + n1, hiP⟩ := by
          simpa using (htag2 i)
        have hdelta2' :
            P2.delta i = P.delta ⟨(i : ℕ) + n1, hiP⟩ := by
          simpa using (hdelta2 i)
        have hF : F ((i : ℕ) + n1) =
            lowerTag f P ⟨(i : ℕ) + n1, hiP⟩ * P.delta ⟨(i : ℕ) + n1, hiP⟩ := by
          simp [F, hiP]
        simp [hF, htag2', hdelta2']
      have hsum := (Fin.sum_univ_eq_sum_range (f := fun i => F (i + n1)) (n := n2))
      exact Eq.trans hsum' hsum
    have hsplit :
        (∑ i ∈ Finset.range n1, F i) +
            ∑ i ∈ Finset.Ico n1 P.n, F i =
          ∑ i ∈ Finset.range P.n, F i := by
      exact Finset.sum_range_add_sum_Ico F (Nat.le_add_right n1 n2)
    have hsplit' :
        ∑ i ∈ Finset.range P.n, F i =
            (∑ i ∈ Finset.range n1, F i) +
            ∑ i ∈ Finset.Ico n1 P.n, F i := by
      simpa using hsplit.symm
    have hIco :
        ∑ i ∈ Finset.Ico n1 P.n, F i =
          ∑ i ∈ Finset.range n2, F (i + n1) := by
      have hshift :=
        (Finset.sum_Ico_add (f := F) (a := 0) (b := n2) (c := n1))
      have hshift' :
          ∑ x ∈ Finset.Ico n1 P.n, F x =
            ∑ x ∈ Finset.Ico 0 n2, F (n1 + x) := by
        simpa [P, Nat.add_comm] using hshift.symm
      simpa [Nat.add_comm] using hshift'
    calc
      lowerDarbouxSum f P =
          ∑ i ∈ Finset.range P.n, F i := hsumP
      _ =
          (∑ i ∈ Finset.range n1, F i) +
            ∑ i ∈ Finset.Ico n1 P.n, F i := hsplit'
      _ =
          (∑ i ∈ Finset.range n1, F i) +
            ∑ i ∈ Finset.range n2, F (i + n1) := by
            simp [hIco]
      _ =
          lowerDarbouxSum f P1 + lowerDarbouxSum f P2 := by
            simp [hsumP1.symm, hsumP2.symm]
  have hsum_upper :
      upperDarbouxSum f P =
        upperDarbouxSum f P1 + upperDarbouxSum f P2 := by
    classical
    let F : ℕ → ℝ := fun i =>
      if h : i < P.n then upperTag f P ⟨i, h⟩ * P.delta ⟨i, h⟩ else 0
    have hsumP :
        upperDarbouxSum f P = ∑ i ∈ Finset.range P.n, F i := by
      have hsum' : upperDarbouxSum f P = ∑ i : Fin P.n, F i := by
        unfold upperDarbouxSum
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hiP : (i : ℕ) < P.n := i.isLt
        simp [F, hiP]
      have hsum := (Fin.sum_univ_eq_sum_range (f := F) (n := P.n))
      exact Eq.trans hsum' hsum
    have hsumP1 :
        upperDarbouxSum f P1 = ∑ i ∈ Finset.range n1, F i := by
      have hsum' : upperDarbouxSum f P1 = ∑ i : Fin n1, F i := by
        unfold upperDarbouxSum
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hiP : (i : ℕ) < P.n := by
          have hi'' : (i : ℕ) < n1 + n2 := Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
          simpa [P] using hi''
        have hcast : (Fin.castLE (Nat.le_add_right n1 n2) i : Fin P.n) = ⟨i, hiP⟩ := by
          rfl
        simp [F, hiP, htag1_upper, hdelta1_upper, hcast]
      have hsum := (Fin.sum_univ_eq_sum_range (f := F) (n := n1))
      exact Eq.trans hsum' hsum
    have hsumP2 :
        upperDarbouxSum f P2 = ∑ i ∈ Finset.range n2, F (i + n1) := by
      have hsum' : upperDarbouxSum f P2 = ∑ i : Fin n2, F (i + n1) := by
        unfold upperDarbouxSum
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hiP : (i : ℕ) + n1 < P.n := by
          have hi'' : (i : ℕ) + n1 < n2 + n1 := Nat.add_lt_add_right i.isLt n1
          simpa [Nat.add_comm, P] using hi''
        have htag2' :
            upperTag f P2 i = upperTag f P ⟨(i : ℕ) + n1, hiP⟩ := by
          simpa using (htag2_upper i)
        have hdelta2' :
            P2.delta i = P.delta ⟨(i : ℕ) + n1, hiP⟩ := by
          simpa using (hdelta2_upper i)
        have hF : F ((i : ℕ) + n1) =
            upperTag f P ⟨(i : ℕ) + n1, hiP⟩ * P.delta ⟨(i : ℕ) + n1, hiP⟩ := by
          simp [F, hiP]
        simp [hF, htag2', hdelta2']
      have hsum := (Fin.sum_univ_eq_sum_range (f := fun i => F (i + n1)) (n := n2))
      exact Eq.trans hsum' hsum
    have hsplit :
        (∑ i ∈ Finset.range n1, F i) +
            ∑ i ∈ Finset.Ico n1 P.n, F i =
          ∑ i ∈ Finset.range P.n, F i := by
      exact Finset.sum_range_add_sum_Ico F (Nat.le_add_right n1 n2)
    have hsplit' :
        ∑ i ∈ Finset.range P.n, F i =
            (∑ i ∈ Finset.range n1, F i) +
            ∑ i ∈ Finset.Ico n1 P.n, F i := by
      simpa using hsplit.symm
    have hIco :
        ∑ i ∈ Finset.Ico n1 P.n, F i =
          ∑ i ∈ Finset.range n2, F (i + n1) := by
      have hshift :=
        (Finset.sum_Ico_add (f := F) (a := 0) (b := n2) (c := n1))
      have hshift' :
          ∑ x ∈ Finset.Ico n1 P.n, F x =
            ∑ x ∈ Finset.Ico 0 n2, F (n1 + x) := by
        simpa [P, Nat.add_comm] using hshift.symm
      simpa [Nat.add_comm] using hshift'
    calc
      upperDarbouxSum f P =
          ∑ i ∈ Finset.range P.n, F i := hsumP
      _ =
          (∑ i ∈ Finset.range n1, F i) +
            ∑ i ∈ Finset.Ico n1 P.n, F i := hsplit'
      _ =
          (∑ i ∈ Finset.range n1, F i) +
            ∑ i ∈ Finset.range n2, F (i + n1) := by
            simp [hIco]
      _ =
          upperDarbouxSum f P1 + upperDarbouxSum f P2 := by
            simp [hsumP1.symm, hsumP2.symm]
  exact ⟨P, hbP, hsum_lower, hsum_upper⟩

/-- For a real function bounded on `[a, c]` and `a < b < c`, each lower and upper
Darboux integral over `[a, c]` is the sum of the corresponding integrals over
`[a, b]` and `[b, c]`. -/
lemma darbouxIntegral_add {a b c : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hbc : b < c)
    (hbound : ∃ M : ℝ, ∀ x ∈ Set.Icc a c, |f x| ≤ M) :
    lowerDarbouxIntegral f a c =
        lowerDarbouxIntegral f a b + lowerDarbouxIntegral f b c ∧
      upperDarbouxIntegral f a c =
        upperDarbouxIntegral f a b + upperDarbouxIntegral f b c := by
  classical
  rcases hbound with ⟨M, hM⟩
  have hbound' : ∃ M : ℝ, ∀ x ∈ Set.Icc a c, |f x| ≤ M := ⟨M, hM⟩
  have hmin : ∀ x ∈ Set.Icc a c, -M ≤ f x := by
    intro x hx
    exact (abs_le.mp (hM x hx)).1
  have hmax : ∀ x ∈ Set.Icc a c, f x ≤ M := by
    intro x hx
    exact (abs_le.mp (hM x hx)).2
  have hbound_ab : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M := by
    refine ⟨M, ?_⟩
    intro x hx
    exact hM x ⟨hx.1, le_trans hx.2 (le_of_lt hbc)⟩
  have hbound_bc : ∃ M : ℝ, ∀ x ∈ Set.Icc b c, |f x| ≤ M := by
    refine ⟨M, ?_⟩
    intro x hx
    exact hM x ⟨le_trans (le_of_lt hab) hx.1, hx.2⟩
  constructor
  · have hrestrict :=
      (darbouxIntegral_restrict_to_partitions_with_point (a := a) (b := b) (c := c)
        (f := f) hab hbc hbound').1
    have hmin_ab : ∀ x ∈ Set.Icc a b, -M ≤ f x := by
      intro x hx
      exact hmin x ⟨hx.1, le_trans hx.2 (le_of_lt hbc)⟩
    have hmax_ab : ∀ x ∈ Set.Icc a b, f x ≤ M := by
      intro x hx
      exact hmax x ⟨hx.1, le_trans hx.2 (le_of_lt hbc)⟩
    have hmin_bc : ∀ x ∈ Set.Icc b c, -M ≤ f x := by
      intro x hx
      exact hmin x ⟨le_trans (le_of_lt hab) hx.1, hx.2⟩
    have hmax_bc : ∀ x ∈ Set.Icc b c, f x ≤ M := by
      intro x hx
      exact hmax x ⟨le_trans (le_of_lt hab) hx.1, hx.2⟩
    have hBddAbove_ab :
        BddAbove (Set.range (fun P : IntervalPartition a b => lowerDarbouxSum f P)) := by
      refine ⟨M * (b - a), ?_⟩
      intro y hy
      rcases hy with ⟨P, rfl⟩
      have hsum :=
        lower_upper_sum_bounds (f := f) (a := a) (b := b) (m := -M) (M := M) hmin_ab hmax_ab P
      exact le_trans hsum.2.1 hsum.2.2
    have hBddAbove_bc :
        BddAbove (Set.range (fun P : IntervalPartition b c => lowerDarbouxSum f P)) := by
      refine ⟨M * (c - b), ?_⟩
      intro y hy
      rcases hy with ⟨P, rfl⟩
      have hsum :=
        lower_upper_sum_bounds (f := f) (a := b) (b := c) (m := -M) (M := M) hmin_bc hmax_bc P
      exact le_trans hsum.2.1 hsum.2.2
    have hS_nonempty :
        (Set.range (fun P :
          {P : IntervalPartition a c // b ∈ Set.range P.points} =>
            lowerDarbouxSum f P.1)).Nonempty := by
      rcases intervalPartition_three_points (a := a) (b := b) (c := c) hab hbc with ⟨P0, hbP0⟩
      refine ⟨lowerDarbouxSum f P0, ?_⟩
      exact ⟨⟨P0, hbP0⟩, rfl⟩
    have hle :
        sSup (Set.range (fun P :
          {P : IntervalPartition a c // b ∈ Set.range P.points} =>
            lowerDarbouxSum f P.1)) ≤
          lowerDarbouxIntegral f a b + lowerDarbouxIntegral f b c := by
      refine csSup_le hS_nonempty ?_
      intro y hy
      rcases hy with ⟨P, rfl⟩
      rcases intervalPartition_split_at_point (f := f) (P := P.1) P.2 with
        ⟨P1, P2, hsum_lower, _⟩
      have hle1 : lowerDarbouxSum f P1 ≤ lowerDarbouxIntegral f a b := by
        have hsup := le_csSup hBddAbove_ab (by exact ⟨P1, rfl⟩)
        simpa [lowerDarbouxIntegral] using hsup
      have hle2 : lowerDarbouxSum f P2 ≤ lowerDarbouxIntegral f b c := by
        have hsup := le_csSup hBddAbove_bc (by exact ⟨P2, rfl⟩)
        simpa [lowerDarbouxIntegral] using hsup
      calc
        lowerDarbouxSum f P.1 =
            lowerDarbouxSum f P1 + lowerDarbouxSum f P2 := hsum_lower
        _ ≤ lowerDarbouxIntegral f a b + lowerDarbouxIntegral f b c := add_le_add hle1 hle2
    have hle' : lowerDarbouxIntegral f a c ≤
        lowerDarbouxIntegral f a b + lowerDarbouxIntegral f b c := by
      simpa [hrestrict] using hle
    refine le_antisymm hle' ?_
    have hnonempty_ab :
        (Set.range (fun P : IntervalPartition a b => lowerDarbouxSum f P)).Nonempty := by
      obtain ⟨P0⟩ := intervalPartition_nonempty (a := a) (b := b) (le_of_lt hab)
      refine ⟨lowerDarbouxSum f P0, ?_⟩
      exact ⟨P0, rfl⟩
    have hnonempty_bc :
        (Set.range (fun P : IntervalPartition b c => lowerDarbouxSum f P)).Nonempty := by
      obtain ⟨P0⟩ := intervalPartition_nonempty (a := b) (b := c) (le_of_lt hbc)
      refine ⟨lowerDarbouxSum f P0, ?_⟩
      exact ⟨P0, rfl⟩
    have hBddAbove_S :
        BddAbove (Set.range (fun P :
          {P : IntervalPartition a c // b ∈ Set.range P.points} =>
            lowerDarbouxSum f P.1)) := by
      refine ⟨M * (c - a), ?_⟩
      intro y hy
      rcases hy with ⟨P, rfl⟩
      have hsum :=
        lower_upper_sum_bounds (f := f) (a := a) (b := c) (m := -M) (M := M) hmin hmax P.1
      exact le_trans hsum.2.1 hsum.2.2
    by_contra hlt
    set S := Set.range (fun P :
      {P : IntervalPartition a c // b ∈ Set.range P.points} =>
        lowerDarbouxSum f P.1)
    set A : ℝ := lowerDarbouxIntegral f a b + lowerDarbouxIntegral f b c
    set B : ℝ := sSup S
    have hlt' : B < A := by
      have hlt'' : lowerDarbouxIntegral f a c < A := lt_of_not_ge hlt
      simpa [A, B, S, hrestrict] using hlt''
    set ε : ℝ := (A - B) / 2
    have hεpos : 0 < ε := by
      have hεpos' : 0 < (A - B) / 2 := by linarith [hlt']
      simpa [ε] using hεpos'
    have hlt1 :
        lowerDarbouxIntegral f a b - ε / 2 <
          sSup (Set.range (fun P : IntervalPartition a b => lowerDarbouxSum f P)) := by
      have hlt1' : lowerDarbouxIntegral f a b - ε / 2 < lowerDarbouxIntegral f a b := by
        linarith [hεpos]
      simpa [lowerDarbouxIntegral] using hlt1'
    obtain ⟨y1, ⟨P1, rfl⟩, hP1⟩ := exists_lt_of_lt_csSup hnonempty_ab hlt1
    have hlt2 :
        lowerDarbouxIntegral f b c - ε / 2 <
          sSup (Set.range (fun P : IntervalPartition b c => lowerDarbouxSum f P)) := by
      have hlt2' : lowerDarbouxIntegral f b c - ε / 2 < lowerDarbouxIntegral f b c := by
        linarith [hεpos]
      simpa [lowerDarbouxIntegral] using hlt2'
    obtain ⟨y2, ⟨P2, rfl⟩, hP2⟩ := exists_lt_of_lt_csSup hnonempty_bc hlt2
    rcases intervalPartition_append (f := f) P1 P2 with ⟨P, hbP, hsum_lower, _⟩
    have hsum_gt : A - ε < lowerDarbouxSum f P := by
      have hsum_gt' :
          A - ε < lowerDarbouxSum f P1 + lowerDarbouxSum f P2 := by
        linarith [hP1, hP2]
      simpa [hsum_lower] using hsum_gt'
    have hmem : lowerDarbouxSum f P ∈ S := by
      exact ⟨⟨P, hbP⟩, rfl⟩
    have hle_sup : lowerDarbouxSum f P ≤ B := by
      have hle' := le_csSup hBddAbove_S hmem
      simpa [B] using hle'
    have hgt : B < A - ε := by
      have hgt' : B < A - (A - B) / 2 := by linarith [hlt']
      simpa [ε] using hgt'
    linarith
  · have hrestrict :=
      (darbouxIntegral_restrict_to_partitions_with_point (a := a) (b := b) (c := c)
        (f := f) hab hbc hbound').2
    have hmin_ab : ∀ x ∈ Set.Icc a b, -M ≤ f x := by
      intro x hx
      exact hmin x ⟨hx.1, le_trans hx.2 (le_of_lt hbc)⟩
    have hmax_ab : ∀ x ∈ Set.Icc a b, f x ≤ M := by
      intro x hx
      exact hmax x ⟨hx.1, le_trans hx.2 (le_of_lt hbc)⟩
    have hmin_bc : ∀ x ∈ Set.Icc b c, -M ≤ f x := by
      intro x hx
      exact hmin x ⟨le_trans (le_of_lt hab) hx.1, hx.2⟩
    have hmax_bc : ∀ x ∈ Set.Icc b c, f x ≤ M := by
      intro x hx
      exact hmax x ⟨le_trans (le_of_lt hab) hx.1, hx.2⟩
    have hBddBelow_ab :
        BddBelow (Set.range (fun P : IntervalPartition a b => upperDarbouxSum f P)) := by
      refine ⟨(-M) * (b - a), ?_⟩
      intro y hy
      rcases hy with ⟨P, rfl⟩
      have hsum :=
        lower_upper_sum_bounds (f := f) (a := a) (b := b) (m := -M) (M := M) hmin_ab hmax_ab P
      exact le_trans hsum.1 hsum.2.1
    have hBddBelow_bc :
        BddBelow (Set.range (fun P : IntervalPartition b c => upperDarbouxSum f P)) := by
      refine ⟨(-M) * (c - b), ?_⟩
      intro y hy
      rcases hy with ⟨P, rfl⟩
      have hsum :=
        lower_upper_sum_bounds (f := f) (a := b) (b := c) (m := -M) (M := M) hmin_bc hmax_bc P
      exact le_trans hsum.1 hsum.2.1
    have hT_nonempty :
        (Set.range (fun P :
          {P : IntervalPartition a c // b ∈ Set.range P.points} =>
            upperDarbouxSum f P.1)).Nonempty := by
      rcases intervalPartition_three_points (a := a) (b := b) (c := c) hab hbc with ⟨P0, hbP0⟩
      refine ⟨upperDarbouxSum f P0, ?_⟩
      exact ⟨⟨P0, hbP0⟩, rfl⟩
    have hle :
        upperDarbouxIntegral f a b + upperDarbouxIntegral f b c ≤
          sInf (Set.range (fun P :
            {P : IntervalPartition a c // b ∈ Set.range P.points} =>
              upperDarbouxSum f P.1)) := by
      refine le_csInf hT_nonempty ?_
      intro y hy
      rcases hy with ⟨P, rfl⟩
      rcases intervalPartition_split_at_point (f := f) (P := P.1) P.2 with
        ⟨P1, P2, _, hsum_upper⟩
      have hle1 : upperDarbouxIntegral f a b ≤ upperDarbouxSum f P1 := by
        have hinf := csInf_le hBddBelow_ab (by exact ⟨P1, rfl⟩)
        simpa [upperDarbouxIntegral] using hinf
      have hle2 : upperDarbouxIntegral f b c ≤ upperDarbouxSum f P2 := by
        have hinf := csInf_le hBddBelow_bc (by exact ⟨P2, rfl⟩)
        simpa [upperDarbouxIntegral] using hinf
      calc
        upperDarbouxIntegral f a b + upperDarbouxIntegral f b c
            ≤ upperDarbouxSum f P1 + upperDarbouxSum f P2 := add_le_add hle1 hle2
        _ = upperDarbouxSum f P.1 := hsum_upper.symm
    have hle' : upperDarbouxIntegral f a b + upperDarbouxIntegral f b c ≤
        upperDarbouxIntegral f a c := by
      simpa [hrestrict] using hle
    refine le_antisymm ?_ hle'
    have hnonempty_ab :
        (Set.range (fun P : IntervalPartition a b => upperDarbouxSum f P)).Nonempty := by
      obtain ⟨P0⟩ := intervalPartition_nonempty (a := a) (b := b) (le_of_lt hab)
      refine ⟨upperDarbouxSum f P0, ?_⟩
      exact ⟨P0, rfl⟩
    have hnonempty_bc :
        (Set.range (fun P : IntervalPartition b c => upperDarbouxSum f P)).Nonempty := by
      obtain ⟨P0⟩ := intervalPartition_nonempty (a := b) (b := c) (le_of_lt hbc)
      refine ⟨upperDarbouxSum f P0, ?_⟩
      exact ⟨P0, rfl⟩
    have hBddBelow_S :
        BddBelow (Set.range (fun P :
          {P : IntervalPartition a c // b ∈ Set.range P.points} =>
            upperDarbouxSum f P.1)) := by
      refine ⟨(-M) * (c - a), ?_⟩
      intro y hy
      rcases hy with ⟨P, rfl⟩
      have hsum :=
        lower_upper_sum_bounds (f := f) (a := a) (b := c) (m := -M) (M := M) hmin hmax P.1
      exact le_trans hsum.1 hsum.2.1
    by_contra hlt
    set S := Set.range (fun P :
      {P : IntervalPartition a c // b ∈ Set.range P.points} =>
        upperDarbouxSum f P.1)
    set A : ℝ := upperDarbouxIntegral f a b + upperDarbouxIntegral f b c
    set B : ℝ := sInf S
    have hlt' : A < B := by
      have hlt'' : A < upperDarbouxIntegral f a c := lt_of_not_ge hlt
      simpa [A, B, S, hrestrict] using hlt''
    set ε : ℝ := (B - A) / 2
    have hεpos : 0 < ε := by
      have hεpos' : 0 < (B - A) / 2 := by linarith [hlt']
      simpa [ε] using hεpos'
    have hlt1 :
        sInf (Set.range (fun P : IntervalPartition a b => upperDarbouxSum f P)) <
          upperDarbouxIntegral f a b + ε / 2 := by
      have hlt1' : upperDarbouxIntegral f a b < upperDarbouxIntegral f a b + ε / 2 := by
        linarith [hεpos]
      simpa [upperDarbouxIntegral] using hlt1'
    obtain ⟨y1, ⟨P1, rfl⟩, hP1⟩ := exists_lt_of_csInf_lt hnonempty_ab hlt1
    have hlt2 :
        sInf (Set.range (fun P : IntervalPartition b c => upperDarbouxSum f P)) <
          upperDarbouxIntegral f b c + ε / 2 := by
      have hlt2' : upperDarbouxIntegral f b c < upperDarbouxIntegral f b c + ε / 2 := by
        linarith [hεpos]
      simpa [upperDarbouxIntegral] using hlt2'
    obtain ⟨y2, ⟨P2, rfl⟩, hP2⟩ := exists_lt_of_csInf_lt hnonempty_bc hlt2
    rcases intervalPartition_append (f := f) P1 P2 with ⟨P, hbP, _, hsum_upper⟩
    have hsum_lt : upperDarbouxSum f P < A + ε := by
      have hsum_lt' :
          upperDarbouxSum f P1 + upperDarbouxSum f P2 < A + ε := by
        linarith [hP1, hP2]
      simpa [hsum_upper, add_comm, add_left_comm, add_assoc] using hsum_lt'
    have hmem : upperDarbouxSum f P ∈ S := by
      exact ⟨⟨P, hbP⟩, rfl⟩
    have hle_inf : B ≤ upperDarbouxSum f P := by
      have hle' := csInf_le hBddBelow_S hmem
      simpa [B] using hle'
    have hgt : A + ε < B := by
      have hgt' : A + (B - A) / 2 < B := by linarith [hlt']
      simpa [ε] using hgt'
    linarith

/-- For `a < b < c`, a real function is Riemann integrable on `[a, c]` if and only
if it is Riemann integrable on both `[a, b]` and `[b, c]`. -/
lemma riemannIntegrableOn_interval_split {a b c : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hbc : b < c) :
    RiemannIntegrableOn f a c ↔
      RiemannIntegrableOn f a b ∧ RiemannIntegrableOn f b c := by
  classical
  constructor
  · intro hf
    rcases hf with ⟨hbound, hEq⟩
    rcases hbound with ⟨M, hM⟩
    have hbound_ab : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M := by
      refine ⟨M, ?_⟩
      intro x hx
      exact hM x ⟨hx.1, le_trans hx.2 (le_of_lt hbc)⟩
    have hbound_bc : ∃ M : ℝ, ∀ x ∈ Set.Icc b c, |f x| ≤ M := by
      refine ⟨M, ?_⟩
      intro x hx
      exact hM x ⟨le_trans (le_of_lt hab) hx.1, hx.2⟩
    have hmin_ab : ∀ x ∈ Set.Icc a b, -M ≤ f x := by
      intro x hx
      exact (abs_le.mp (hM x ⟨hx.1, le_trans hx.2 (le_of_lt hbc)⟩)).1
    have hmax_ab : ∀ x ∈ Set.Icc a b, f x ≤ M := by
      intro x hx
      exact (abs_le.mp (hM x ⟨hx.1, le_trans hx.2 (le_of_lt hbc)⟩)).2
    have hmin_bc : ∀ x ∈ Set.Icc b c, -M ≤ f x := by
      intro x hx
      exact (abs_le.mp (hM x ⟨le_trans (le_of_lt hab) hx.1, hx.2⟩)).1
    have hmax_bc : ∀ x ∈ Set.Icc b c, f x ≤ M := by
      intro x hx
      exact (abs_le.mp (hM x ⟨le_trans (le_of_lt hab) hx.1, hx.2⟩)).2
    have hle_ab :
        lowerDarbouxIntegral f a b ≤ upperDarbouxIntegral f a b := by
      have hbounds_ab :=
        lower_upper_integral_bounds (f := f) (a := a) (b := b) (m := -M) (M := M)
          (le_of_lt hab) hmin_ab hmax_ab
      exact hbounds_ab.2.1
    have hle_bc :
        lowerDarbouxIntegral f b c ≤ upperDarbouxIntegral f b c := by
      have hbounds_bc :=
        lower_upper_integral_bounds (f := f) (a := b) (b := c) (m := -M) (M := M)
          (le_of_lt hbc) hmin_bc hmax_bc
      exact hbounds_bc.2.1
    have hsplit :=
      darbouxIntegral_add (a := a) (b := b) (c := c) (f := f) hab hbc ⟨M, hM⟩
    have hsum :
        lowerDarbouxIntegral f a b + lowerDarbouxIntegral f b c =
          upperDarbouxIntegral f a b + upperDarbouxIntegral f b c := by
      calc
        lowerDarbouxIntegral f a b + lowerDarbouxIntegral f b c =
            lowerDarbouxIntegral f a c := by
            simpa using hsplit.1.symm
        _ = upperDarbouxIntegral f a c := hEq
        _ = upperDarbouxIntegral f a b + upperDarbouxIntegral f b c := by
            simpa using hsplit.2
    have hEq_ab :
        lowerDarbouxIntegral f a b = upperDarbouxIntegral f a b := by
      linarith [hsum, hle_ab, hle_bc]
    have hEq_bc :
        lowerDarbouxIntegral f b c = upperDarbouxIntegral f b c := by
      linarith [hsum, hle_ab, hle_bc]
    exact ⟨⟨hbound_ab, hEq_ab⟩, ⟨hbound_bc, hEq_bc⟩⟩
  · rintro ⟨hf_ab, hf_bc⟩
    rcases hf_ab with ⟨hbound_ab, hEq_ab⟩
    rcases hf_bc with ⟨hbound_bc, hEq_bc⟩
    rcases hbound_ab with ⟨M1, hM1⟩
    rcases hbound_bc with ⟨M2, hM2⟩
    have hbound_ac : ∃ M : ℝ, ∀ x ∈ Set.Icc a c, |f x| ≤ M := by
      refine ⟨max M1 M2, ?_⟩
      intro x hx
      have hxb : x ≤ b ∨ b ≤ x := le_total x b
      cases hxb with
      | inl hxb =>
          have hxab : x ∈ Set.Icc a b := ⟨hx.1, hxb⟩
          exact le_trans (hM1 x hxab) (le_max_left _ _)
      | inr hbx =>
          have hxbc : x ∈ Set.Icc b c := ⟨hbx, hx.2⟩
          exact le_trans (hM2 x hxbc) (le_max_right _ _)
    have hsplit :=
      darbouxIntegral_add (a := a) (b := b) (c := c) (f := f) hab hbc hbound_ac
    have hEq_ac :
        lowerDarbouxIntegral f a c = upperDarbouxIntegral f a c := by
      calc
        lowerDarbouxIntegral f a c =
            lowerDarbouxIntegral f a b + lowerDarbouxIntegral f b c := hsplit.1
        _ = upperDarbouxIntegral f a b + upperDarbouxIntegral f b c := by
            simp [hEq_ab, hEq_bc]
        _ = upperDarbouxIntegral f a c := by
            simpa using hsplit.2.symm
    exact ⟨hbound_ac, hEq_ac⟩

/-- If `a < b < c` and a real function is Riemann integrable on `[a, c]`, then it
is integrable on both adjacent subintervals and its integral over `[a, c]` is
the sum of its integrals over `[a, b]` and `[b, c]`. -/
lemma riemannIntegral_add_adjacent_intervals {a b c : ℝ} {f : ℝ → ℝ} (hab : a < b) (hbc : b < c)
    (hf : RiemannIntegrableOn f a c) :
    ∃ hf_ab : RiemannIntegrableOn f a b,
      ∃ hf_bc : RiemannIntegrableOn f b c,
        riemannIntegral f a c hf =
          riemannIntegral f a b hf_ab + riemannIntegral f b c hf_bc := by
  classical
  obtain ⟨hf_ab, hf_bc⟩ := (riemannIntegrableOn_interval_split hab hbc).1 hf
  refine ⟨hf_ab, hf_bc, ?_⟩
  rcases hf with ⟨hbound, _⟩
  have hsplit :=
    darbouxIntegral_add (a := a) (b := b) (c := c) (f := f) hab hbc hbound
  simpa [riemannIntegral] using hsplit.1

/-- A real function Riemann integrable on `[a, b]` is Riemann integrable on every
closed subinterval `[c, d]` with `a ≤ c ≤ d ≤ b`, including singletons. -/
lemma RiemannIntegrableOn.subinterval {a b c d : ℝ} {f : ℝ → ℝ}
    (hf : RiemannIntegrableOn f a b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    RiemannIntegrableOn f c d := by
  classical
  by_cases hcd' : c = d
  · subst d
    have hbound : ∃ M : ℝ, ∀ x ∈ Set.Icc c c, |f x| ≤ M := by
      refine ⟨|f c|, ?_⟩
      intro x hx
      have hx' : x = c := le_antisymm hx.2 hx.1
      simp [hx']
    rcases hbound with ⟨M, hM⟩
    have hmin : ∀ x ∈ Set.Icc c c, -M ≤ f x := by
      intro x hx
      have hx' : x = c := le_antisymm hx.2 hx.1
      have hmin_c : -M ≤ f c := (abs_le.mp (hM c ⟨le_rfl, le_rfl⟩)).1
      simpa [hx'] using hmin_c
    have hmax : ∀ x ∈ Set.Icc c c, f x ≤ M := by
      intro x hx
      have hx' : x = c := le_antisymm hx.2 hx.1
      have hmax_c : f c ≤ M := (abs_le.mp (hM c ⟨le_rfl, le_rfl⟩)).2
      simpa [hx'] using hmax_c
    have hbounds :=
      lower_upper_integral_bounds (f := f) (a := c) (b := c) (m := -M) (M := M)
        (by rfl) hmin hmax
    have hEq : lowerDarbouxIntegral f c c = upperDarbouxIntegral f c c := by
      have hlower : 0 ≤ lowerDarbouxIntegral f c c := by
        simpa using hbounds.1
      have hupper : upperDarbouxIntegral f c c ≤ 0 := by
        simpa using hbounds.2.2
      have hle : lowerDarbouxIntegral f c c ≤ upperDarbouxIntegral f c c := hbounds.2.1
      linarith
    exact ⟨⟨M, hM⟩, hEq⟩
  · have hcdlt : c < d := lt_of_le_of_ne hcd hcd'
    by_cases hca : a = c
    · subst hca
      by_cases hdb' : d = b
      · subst hdb'
        simpa using hf
      · have hdb_lt : d < b := lt_of_le_of_ne hdb hdb'
        have had : a < d := by simpa using hcdlt
        have hsplit :=
          (riemannIntegrableOn_interval_split (a := a) (b := d) (c := b) had hdb_lt).1 hf
        simpa using hsplit.1
    · have hca_lt : a < c := lt_of_le_of_ne hac hca
      by_cases hdb' : d = b
      · subst d
        have hcb_lt : c < b := by simpa using hcdlt
        have hsplit :=
          (riemannIntegrableOn_interval_split (a := a) (b := c) (c := b) hca_lt hcb_lt).1 hf
        simpa using hsplit.2
      · have hdb_lt : d < b := lt_of_le_of_ne hdb hdb'
        have had : a < d := lt_trans hca_lt hcdlt
        have hsplit1 :=
          (riemannIntegrableOn_interval_split (a := a) (b := d) (c := b) had hdb_lt).1 hf
        have hf_ad : RiemannIntegrableOn f a d := hsplit1.1
        have hsplit2 :=
          (riemannIntegrableOn_interval_split (a := a) (b := c) (c := d) hca_lt hcdlt).1 hf_ad
        simpa using hsplit2.2

/-- For functions `f` and `g` bounded on `[a, b]`, the
upper Darboux integral of their sum is at most the sum of their upper Darboux
integrals, and the lower Darboux integral of their sum is at least the sum of
their lower Darboux integrals. -/
lemma darbouxIntegral_add_le_add {a b : ℝ} {f g : ℝ → ℝ}
    (hbound_f : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (hbound_g : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |g x| ≤ M) :
    upperDarbouxIntegral (fun x => f x + g x) a b ≤
        upperDarbouxIntegral f a b + upperDarbouxIntegral g a b ∧
      lowerDarbouxIntegral (fun x => f x + g x) a b ≥
        lowerDarbouxIntegral f a b + lowerDarbouxIntegral g a b := by
  classical
  by_cases hab : a ≤ b
  · rcases hbound_f with ⟨Mf, hMf⟩
    rcases hbound_g with ⟨Mg, hMg⟩
    have hbound_f' : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M := ⟨Mf, hMf⟩
    have hbound_g' : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |g x| ≤ M := ⟨Mg, hMg⟩
    have hmin_f : ∀ x ∈ Set.Icc a b, -Mf ≤ f x := by
      intro x hx
      exact (abs_le.mp (hMf x hx)).1
    have hmax_f : ∀ x ∈ Set.Icc a b, f x ≤ Mf := by
      intro x hx
      exact (abs_le.mp (hMf x hx)).2
    have hmin_g : ∀ x ∈ Set.Icc a b, -Mg ≤ g x := by
      intro x hx
      exact (abs_le.mp (hMg x hx)).1
    have hmax_g : ∀ x ∈ Set.Icc a b, g x ≤ Mg := by
      intro x hx
      exact (abs_le.mp (hMg x hx)).2
    have subinterval_subset (P : IntervalPartition a b) (i : Fin P.n) :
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
    have lowerTag_add (P : IntervalPartition a b) (i : Fin P.n) :
        lowerTag (fun x => f x + g x) P i ≥ lowerTag f P i + lowerTag g P i := by
      have hnonempty :
          ((fun x => f x + g x) ''
            Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)).Nonempty := by
        have hle : P.points (Fin.castSucc i) ≤ P.points i.succ :=
          le_of_lt (P.mono (Fin.castSucc_lt_succ (i := i)))
        refine ⟨f (P.points (Fin.castSucc i)) + g (P.points (Fin.castSucc i)), ?_⟩
        exact ⟨P.points (Fin.castSucc i), ⟨le_rfl, hle⟩, rfl⟩
      have hlow_f :
          ∀ x ∈ Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ),
            lowerTag f P i ≤ f x := by
        intro x hx
        have hbdd : BddBelow (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)) := by
          refine ⟨-Mf, ?_⟩
          intro y hy
          rcases hy with ⟨x', hx', rfl⟩
          exact hmin_f x' (subinterval_subset P i hx')
        have hxmem :
            f x ∈ f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ) :=
          ⟨x, hx, rfl⟩
        simpa [lowerTag] using (csInf_le hbdd hxmem)
      have hlow_g :
          ∀ x ∈ Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ),
            lowerTag g P i ≤ g x := by
        intro x hx
        have hbdd : BddBelow (g '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)) := by
          refine ⟨-Mg, ?_⟩
          intro y hy
          rcases hy with ⟨x', hx', rfl⟩
          exact hmin_g x' (subinterval_subset P i hx')
        have hxmem :
            g x ∈ g '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ) :=
          ⟨x, hx, rfl⟩
        simpa [lowerTag] using (csInf_le hbdd hxmem)
      refine le_csInf hnonempty ?_
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact add_le_add (hlow_f x hx) (hlow_g x hx)
    have upperTag_add (P : IntervalPartition a b) (i : Fin P.n) :
        upperTag (fun x => f x + g x) P i ≤ upperTag f P i + upperTag g P i := by
      have hnonempty :
          ((fun x => f x + g x) ''
            Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)).Nonempty := by
        have hle : P.points (Fin.castSucc i) ≤ P.points i.succ :=
          le_of_lt (P.mono (Fin.castSucc_lt_succ (i := i)))
        refine ⟨f (P.points (Fin.castSucc i)) + g (P.points (Fin.castSucc i)), ?_⟩
        exact ⟨P.points (Fin.castSucc i), ⟨le_rfl, hle⟩, rfl⟩
      have hupp_f :
          ∀ x ∈ Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ),
            f x ≤ upperTag f P i := by
        intro x hx
        have hbdd : BddAbove (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)) := by
          refine ⟨Mf, ?_⟩
          intro y hy
          rcases hy with ⟨x', hx', rfl⟩
          exact hmax_f x' (subinterval_subset P i hx')
        have hxmem :
            f x ∈ f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ) :=
          ⟨x, hx, rfl⟩
        simpa [upperTag] using (le_csSup hbdd hxmem)
      have hupp_g :
          ∀ x ∈ Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ),
            g x ≤ upperTag g P i := by
        intro x hx
        have hbdd : BddAbove (g '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)) := by
          refine ⟨Mg, ?_⟩
          intro y hy
          rcases hy with ⟨x', hx', rfl⟩
          exact hmax_g x' (subinterval_subset P i hx')
        have hxmem :
            g x ∈ g '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ) :=
          ⟨x, hx, rfl⟩
        simpa [upperTag] using (le_csSup hbdd hxmem)
      refine csSup_le hnonempty ?_
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact add_le_add (hupp_f x hx) (hupp_g x hx)
    have lowerSum_add (P : IntervalPartition a b) :
        lowerDarbouxSum f P + lowerDarbouxSum g P ≤
          lowerDarbouxSum (fun x => f x + g x) P := by
      have hdelta_nonneg (i : Fin P.n) : 0 ≤ P.delta i := by
        refine sub_nonneg.mpr ?_
        exact le_of_lt (P.mono (Fin.castSucc_lt_succ (i := i)))
      calc
        lowerDarbouxSum f P + lowerDarbouxSum g P
            = ∑ i : Fin P.n,
                (lowerTag f P i * P.delta i + lowerTag g P i * P.delta i) := by
                  symm
                  exact
                    (Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin P.n)))
                      (f := fun i => lowerTag f P i * P.delta i)
                      (g := fun i => lowerTag g P i * P.delta i))
        _ = ∑ i : Fin P.n, (lowerTag f P i + lowerTag g P i) * P.delta i := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              ring
        _ ≤ ∑ i : Fin P.n, lowerTag (fun x => f x + g x) P i * P.delta i := by
              refine Finset.sum_le_sum ?_
              intro i hi
              have hle := lowerTag_add P i
              exact mul_le_mul_of_nonneg_right hle (hdelta_nonneg i)
        _ = lowerDarbouxSum (fun x => f x + g x) P := by
              rfl
    have upperSum_add (P : IntervalPartition a b) :
        upperDarbouxSum (fun x => f x + g x) P ≤
          upperDarbouxSum f P + upperDarbouxSum g P := by
      have hdelta_nonneg (i : Fin P.n) : 0 ≤ P.delta i := by
        refine sub_nonneg.mpr ?_
        exact le_of_lt (P.mono (Fin.castSucc_lt_succ (i := i)))
      calc
        upperDarbouxSum (fun x => f x + g x) P
            = ∑ i : Fin P.n, upperTag (fun x => f x + g x) P i * P.delta i := by
                  rfl
        _ ≤ ∑ i : Fin P.n, (upperTag f P i + upperTag g P i) * P.delta i := by
              refine Finset.sum_le_sum ?_
              intro i hi
              have hle := upperTag_add P i
              exact mul_le_mul_of_nonneg_right hle (hdelta_nonneg i)
        _ = ∑ i : Fin P.n,
              (upperTag f P i * P.delta i + upperTag g P i * P.delta i) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              ring
        _ = upperDarbouxSum f P + upperDarbouxSum g P := by
              exact
                (Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin P.n)))
                  (f := fun i => upperTag f P i * P.delta i)
                  (g := fun i => upperTag g P i * P.delta i))
    set Mfg : ℝ := Mf + Mg with hMfg_eq
    have hMfg : ∀ x ∈ Set.Icc a b, |f x + g x| ≤ Mfg := by
      intro x hx
      have hf' := hMf x hx
      have hg' := hMg x hx
      have hsum : |f x + g x| ≤ |f x| + |g x| := by
        simpa using (abs_add_le (f x) (g x))
      have hsum' : |f x| + |g x| ≤ Mf + Mg := add_le_add hf' hg'
      exact le_trans hsum (by simpa [hMfg_eq] using hsum')
    have hmin_fg : ∀ x ∈ Set.Icc a b, -Mfg ≤ f x + g x := by
      intro x hx
      exact (abs_le.mp (hMfg x hx)).1
    have hmax_fg : ∀ x ∈ Set.Icc a b, f x + g x ≤ Mfg := by
      intro x hx
      exact (abs_le.mp (hMfg x hx)).2
    have hBddAbove_fg :
        BddAbove (Set.range (fun P : IntervalPartition a b =>
          lowerDarbouxSum (fun x => f x + g x) P)) := by
      refine ⟨Mfg * (b - a), ?_⟩
      intro y hy
      rcases hy with ⟨P, rfl⟩
      have hsum :=
        lower_upper_sum_bounds (f := fun x => f x + g x) (a := a) (b := b) (m := -Mfg)
          (M := Mfg) hmin_fg hmax_fg P
      exact le_trans hsum.2.1 hsum.2.2
    have hBddBelow_fg :
        BddBelow (Set.range (fun P : IntervalPartition a b =>
          upperDarbouxSum (fun x => f x + g x) P)) := by
      refine ⟨(-Mfg) * (b - a), ?_⟩
      intro y hy
      rcases hy with ⟨P, rfl⟩
      have hsum :=
        lower_upper_sum_bounds (f := fun x => f x + g x) (a := a) (b := b) (m := -Mfg)
          (M := Mfg) hmin_fg hmax_fg P
      exact le_trans hsum.1 hsum.2.1
    have hlower_ge :
        lowerDarbouxIntegral f a b + lowerDarbouxIntegral g a b ≤
          lowerDarbouxIntegral (fun x => f x + g x) a b := by
      by_contra hlt
      set A : ℝ := lowerDarbouxIntegral f a b + lowerDarbouxIntegral g a b
      set B : ℝ := lowerDarbouxIntegral (fun x => f x + g x) a b
      have hlt' : B < A := lt_of_not_ge hlt
      set ε : ℝ := (A - B) / 2
      have hεpos : 0 < ε := by
        have hεpos' : 0 < (A - B) / 2 := by linarith [hlt']
        simpa [ε] using hεpos'
      have hnonempty_f :
          (Set.range (fun P : IntervalPartition a b => lowerDarbouxSum f P)).Nonempty := by
        obtain ⟨P0⟩ := intervalPartition_nonempty (a := a) (b := b) hab
        refine ⟨lowerDarbouxSum f P0, ?_⟩
        exact ⟨P0, rfl⟩
      have hnonempty_g :
          (Set.range (fun P : IntervalPartition a b => lowerDarbouxSum g P)).Nonempty := by
        obtain ⟨P0⟩ := intervalPartition_nonempty (a := a) (b := b) hab
        refine ⟨lowerDarbouxSum g P0, ?_⟩
        exact ⟨P0, rfl⟩
      have hlt1 :
          lowerDarbouxIntegral f a b - ε / 2 <
            sSup (Set.range (fun P : IntervalPartition a b => lowerDarbouxSum f P)) := by
        have hlt1' : lowerDarbouxIntegral f a b - ε / 2 < lowerDarbouxIntegral f a b := by
          linarith [hεpos]
        simpa [lowerDarbouxIntegral] using hlt1'
      obtain ⟨y1, ⟨P1, rfl⟩, hP1⟩ := exists_lt_of_lt_csSup hnonempty_f hlt1
      have hlt2 :
          lowerDarbouxIntegral g a b - ε / 2 <
            sSup (Set.range (fun P : IntervalPartition a b => lowerDarbouxSum g P)) := by
        have hlt2' : lowerDarbouxIntegral g a b - ε / 2 < lowerDarbouxIntegral g a b := by
          linarith [hεpos]
        simpa [lowerDarbouxIntegral] using hlt2'
      obtain ⟨y2, ⟨P2, rfl⟩, hP2⟩ := exists_lt_of_lt_csSup hnonempty_g hlt2
      rcases intervalPartition_common_refinement (a := a) (b := b) P1 P2 with
        ⟨Q, hP1Q, hP2Q⟩
      have hle1 : lowerDarbouxSum f P1 ≤ lowerDarbouxSum f Q := by
        exact (lower_upper_sum_refinement (f := f) (a := a) (b := b) hbound_f' hP1Q).1
      have hle2 : lowerDarbouxSum g P2 ≤ lowerDarbouxSum g Q := by
        exact (lower_upper_sum_refinement (f := g) (a := a) (b := b) hbound_g' hP2Q).1
      have hsum_gt' :
          A - ε < lowerDarbouxSum f Q + lowerDarbouxSum g Q := by
        have hP1' : lowerDarbouxIntegral f a b - ε / 2 < lowerDarbouxSum f Q :=
          lt_of_lt_of_le hP1 hle1
        have hP2' : lowerDarbouxIntegral g a b - ε / 2 < lowerDarbouxSum g Q :=
          lt_of_lt_of_le hP2 hle2
        have hsum' :
            (lowerDarbouxIntegral f a b - ε / 2) +
                (lowerDarbouxIntegral g a b - ε / 2) <
              lowerDarbouxSum f Q + lowerDarbouxSum g Q := add_lt_add hP1' hP2'
        linarith [hsum']
      have hsum_gt :
          A - ε < lowerDarbouxSum (fun x => f x + g x) Q :=
        lt_of_lt_of_le hsum_gt' (lowerSum_add Q)
      have hmem :
          lowerDarbouxSum (fun x => f x + g x) Q ∈
            Set.range (fun P : IntervalPartition a b =>
              lowerDarbouxSum (fun x => f x + g x) P) := by
        exact ⟨Q, rfl⟩
      have hle_sup :
          lowerDarbouxSum (fun x => f x + g x) Q ≤ B := by
        have hle' := le_csSup hBddAbove_fg hmem
        simpa [B, lowerDarbouxIntegral] using hle'
      have hlt'' : A - ε < B := lt_of_lt_of_le hsum_gt hle_sup
      have hgt : B < A - ε := by
        have hgt' : B < A - (A - B) / 2 := by linarith [hlt']
        simpa [ε] using hgt'
      linarith
    have hupper_le :
        upperDarbouxIntegral (fun x => f x + g x) a b ≤
          upperDarbouxIntegral f a b + upperDarbouxIntegral g a b := by
      by_contra hlt
      set A : ℝ := upperDarbouxIntegral f a b + upperDarbouxIntegral g a b
      set B : ℝ := upperDarbouxIntegral (fun x => f x + g x) a b
      have hlt' : A < B := lt_of_not_ge hlt
      set ε : ℝ := (B - A) / 2
      have hεpos : 0 < ε := by
        have hεpos' : 0 < (B - A) / 2 := by linarith [hlt']
        simpa [ε] using hεpos'
      have hnonempty_f :
          (Set.range (fun P : IntervalPartition a b => upperDarbouxSum f P)).Nonempty := by
        obtain ⟨P0⟩ := intervalPartition_nonempty (a := a) (b := b) hab
        refine ⟨upperDarbouxSum f P0, ?_⟩
        exact ⟨P0, rfl⟩
      have hnonempty_g :
          (Set.range (fun P : IntervalPartition a b => upperDarbouxSum g P)).Nonempty := by
        obtain ⟨P0⟩ := intervalPartition_nonempty (a := a) (b := b) hab
        refine ⟨upperDarbouxSum g P0, ?_⟩
        exact ⟨P0, rfl⟩
      have hlt1 :
          sInf (Set.range (fun P : IntervalPartition a b => upperDarbouxSum f P)) <
            upperDarbouxIntegral f a b + ε / 2 := by
        have hlt1' : upperDarbouxIntegral f a b < upperDarbouxIntegral f a b + ε / 2 := by
          linarith [hεpos]
        simpa [upperDarbouxIntegral] using hlt1'
      obtain ⟨y1, ⟨P1, rfl⟩, hP1⟩ := exists_lt_of_csInf_lt hnonempty_f hlt1
      have hlt2 :
          sInf (Set.range (fun P : IntervalPartition a b => upperDarbouxSum g P)) <
            upperDarbouxIntegral g a b + ε / 2 := by
        have hlt2' : upperDarbouxIntegral g a b < upperDarbouxIntegral g a b + ε / 2 := by
          linarith [hεpos]
        simpa [upperDarbouxIntegral] using hlt2'
      obtain ⟨y2, ⟨P2, rfl⟩, hP2⟩ := exists_lt_of_csInf_lt hnonempty_g hlt2
      rcases intervalPartition_common_refinement (a := a) (b := b) P1 P2 with
        ⟨Q, hP1Q, hP2Q⟩
      have hle1 : upperDarbouxSum f Q ≤ upperDarbouxSum f P1 := by
        exact (lower_upper_sum_refinement (f := f) (a := a) (b := b) hbound_f' hP1Q).2
      have hle2 : upperDarbouxSum g Q ≤ upperDarbouxSum g P2 := by
        exact (lower_upper_sum_refinement (f := g) (a := a) (b := b) hbound_g' hP2Q).2
      have hsum_lt' : upperDarbouxSum f Q + upperDarbouxSum g Q < A + ε := by
        have hP1' : upperDarbouxSum f Q < upperDarbouxIntegral f a b + ε / 2 :=
          lt_of_le_of_lt hle1 hP1
        have hP2' : upperDarbouxSum g Q < upperDarbouxIntegral g a b + ε / 2 :=
          lt_of_le_of_lt hle2 hP2
        have hsum' :
            upperDarbouxSum f Q + upperDarbouxSum g Q <
              (upperDarbouxIntegral f a b + ε / 2) +
                (upperDarbouxIntegral g a b + ε / 2) := add_lt_add hP1' hP2'
        linarith [hsum']
      have hsum_lt :
          upperDarbouxSum (fun x => f x + g x) Q < A + ε :=
        lt_of_le_of_lt (upperSum_add Q) hsum_lt'
      have hmem :
          upperDarbouxSum (fun x => f x + g x) Q ∈
            Set.range (fun P : IntervalPartition a b =>
              upperDarbouxSum (fun x => f x + g x) P) := by
        exact ⟨Q, rfl⟩
      have hle_inf : B ≤ upperDarbouxSum (fun x => f x + g x) Q := by
        have hle' := csInf_le hBddBelow_fg hmem
        simpa [B, upperDarbouxIntegral] using hle'
      have hlt'' : B < A + ε := lt_of_le_of_lt hle_inf hsum_lt
      have hgt : A + ε < B := by
        have hgt' : A + (B - A) / 2 < B := by linarith [hlt']
        simpa [ε] using hgt'
      linarith
    exact ⟨hupper_le, hlower_ge⟩
  · have hno_lower (f' : ℝ → ℝ) :
        (Set.range (fun P : IntervalPartition a b => lowerDarbouxSum f' P)) = ∅ := by
      ext y
      constructor
      · rintro ⟨P, rfl⟩
        have hmono : Monotone P.points := P.mono.monotone
        have h0 : P.points 0 ≤ P.points (Fin.last P.n) := hmono (Fin.zero_le _)
        have hPab : a ≤ b := by
          simpa [P.left_eq, P.right_eq, Fin.last] using h0
        exact (hab hPab).elim
      · intro hy
        cases hy
    have hno_upper (f' : ℝ → ℝ) :
        (Set.range (fun P : IntervalPartition a b => upperDarbouxSum f' P)) = ∅ := by
      ext y
      constructor
      · rintro ⟨P, rfl⟩
        have hmono : Monotone P.points := P.mono.monotone
        have h0 : P.points 0 ≤ P.points (Fin.last P.n) := hmono (Fin.zero_le _)
        have hPab : a ≤ b := by
          simpa [P.left_eq, P.right_eq, Fin.last] using h0
        exact (hab hPab).elim
      · intro hy
        cases hy
    have hupper :
        upperDarbouxIntegral (fun x => f x + g x) a b ≤
          upperDarbouxIntegral f a b + upperDarbouxIntegral g a b := by
      simp [upperDarbouxIntegral, hno_upper]
    have hlower :
        lowerDarbouxIntegral (fun x => f x + g x) a b ≥
          lowerDarbouxIntegral f a b + lowerDarbouxIntegral g a b := by
      simp [lowerDarbouxIntegral, hno_lower]
    exact ⟨hupper, hlower⟩

open scoped Pointwise

set_option maxHeartbeats 800000 in
/-- If `f` and `g` are Riemann integrable on `[a, b]`, then so are the scalar
multiple `α • f` and the pointwise sum `f + g`. Their integrals are
`α` times the integral of `f` and the sum of the integrals of `f` and `g`,
respectively. -/
lemma riemannIntegral_linearity {a b α : ℝ} {f g : ℝ → ℝ}
    (hf : RiemannIntegrableOn f a b) (hg : RiemannIntegrableOn g a b) :
    (∃ hαf : RiemannIntegrableOn (fun x => α * f x) a b,
        riemannIntegral (fun x => α * f x) a b hαf =
          α * riemannIntegral f a b hf) ∧
      ∃ hfg : RiemannIntegrableOn (fun x => f x + g x) a b,
        riemannIntegral (fun x => f x + g x) a b hfg =
          riemannIntegral f a b hf + riemannIntegral g a b hg := by
  classical
  constructor
  · rcases hf with ⟨hbound_f, hEq_f⟩
    have hbound_αf : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |α * f x| ≤ M := by
      rcases hbound_f with ⟨M, hM⟩
      refine ⟨|α| * M, ?_⟩
      intro x hx
      have hM' := hM x hx
      calc
        |α * f x| = |α| * |f x| := by
          simp
        _ ≤ |α| * M := by
          exact mul_le_mul_of_nonneg_left hM' (abs_nonneg α)
    by_cases hα : 0 ≤ α
    · have lowerTag_mul_nonneg :
          ∀ (P : IntervalPartition a b) (i : Fin P.n),
            lowerTag (fun x => α * f x) P i = α * lowerTag f P i := by
        intro P i
        have himage :
            (fun x => α * f x) '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ) =
              α • (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)) := by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩
            refine ⟨f x, ?_, by simp [smul_eq_mul]⟩
            exact ⟨x, hx, rfl⟩
          · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
            exact ⟨x, hx, rfl⟩
        calc
          lowerTag (fun x => α * f x) P i =
              sInf (α • (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ))) := by
                simp [lowerTag, himage]
          _ = α • sInf (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)) := by
                simpa using Real.sInf_smul_of_nonneg (a := α) hα
                  (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ))
          _ = α * lowerTag f P i := by
                rfl
      have upperTag_mul_nonneg :
          ∀ (P : IntervalPartition a b) (i : Fin P.n),
            upperTag (fun x => α * f x) P i = α * upperTag f P i := by
        intro P i
        have himage :
            (fun x => α * f x) '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ) =
              α • (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)) := by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩
            refine ⟨f x, ?_, by simp [smul_eq_mul]⟩
            exact ⟨x, hx, rfl⟩
          · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
            exact ⟨x, hx, rfl⟩
        calc
          upperTag (fun x => α * f x) P i =
              sSup (α • (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ))) := by
                simp [upperTag, himage]
          _ = α • sSup (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)) := by
                simpa using Real.sSup_smul_of_nonneg (a := α) hα
                  (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ))
          _ = α * upperTag f P i := by
                rfl
      have lowerSum_mul_nonneg (P : IntervalPartition a b) :
          lowerDarbouxSum (fun x => α * f x) P = α * lowerDarbouxSum f P := by
        classical
        calc
          lowerDarbouxSum (fun x => α * f x) P =
              ∑ i : Fin P.n, lowerTag (fun x => α * f x) P i * P.delta i := by
                rfl
          _ = ∑ i : Fin P.n, (α * lowerTag f P i) * P.delta i := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                simp [lowerTag_mul_nonneg]
          _ = ∑ i : Fin P.n, α * (lowerTag f P i * P.delta i) := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                simp [mul_assoc]
          _ = α * ∑ i : Fin P.n, lowerTag f P i * P.delta i := by
                simpa using
                  (Finset.mul_sum (s := (Finset.univ : Finset (Fin P.n)))
                    (f := fun i => lowerTag f P i * P.delta i) α).symm
          _ = α * lowerDarbouxSum f P := by
                rfl
      have upperSum_mul_nonneg (P : IntervalPartition a b) :
          upperDarbouxSum (fun x => α * f x) P = α * upperDarbouxSum f P := by
        classical
        calc
          upperDarbouxSum (fun x => α * f x) P =
              ∑ i : Fin P.n, upperTag (fun x => α * f x) P i * P.delta i := by
                rfl
          _ = ∑ i : Fin P.n, (α * upperTag f P i) * P.delta i := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                simp [upperTag_mul_nonneg]
          _ = ∑ i : Fin P.n, α * (upperTag f P i * P.delta i) := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                simp [mul_assoc]
          _ = α * ∑ i : Fin P.n, upperTag f P i * P.delta i := by
                simpa using
                  (Finset.mul_sum (s := (Finset.univ : Finset (Fin P.n)))
                    (f := fun i => upperTag f P i * P.delta i) α).symm
          _ = α * upperDarbouxSum f P := by
                rfl
      have hLowerInt :
          lowerDarbouxIntegral (fun x => α * f x) a b =
            α * lowerDarbouxIntegral f a b := by
        classical
        calc
          lowerDarbouxIntegral (fun x => α * f x) a b =
              iSup (fun P : IntervalPartition a b =>
                lowerDarbouxSum (fun x => α * f x) P) := by
                simp [lowerDarbouxIntegral, sSup_range]
          _ = iSup (fun P : IntervalPartition a b => α * lowerDarbouxSum f P) := by
                refine iSup_congr ?_
                intro P
                simp [lowerSum_mul_nonneg]
          _ = α * iSup (fun P : IntervalPartition a b => lowerDarbouxSum f P) := by
                simpa [smul_eq_mul] using
                  (Real.smul_iSup_of_nonneg (a := α) hα
                    (f := fun P : IntervalPartition a b => lowerDarbouxSum f P)).symm
          _ = α * lowerDarbouxIntegral f a b := by
                simp [lowerDarbouxIntegral, sSup_range]
      have hUpperInt :
          upperDarbouxIntegral (fun x => α * f x) a b =
            α * upperDarbouxIntegral f a b := by
        classical
        calc
          upperDarbouxIntegral (fun x => α * f x) a b =
              iInf (fun P : IntervalPartition a b =>
                upperDarbouxSum (fun x => α * f x) P) := by
                simp [upperDarbouxIntegral, sInf_range]
          _ = iInf (fun P : IntervalPartition a b => α * upperDarbouxSum f P) := by
                refine iInf_congr ?_
                intro P
                simp [upperSum_mul_nonneg]
          _ = α * iInf (fun P : IntervalPartition a b => upperDarbouxSum f P) := by
                simpa [smul_eq_mul] using
                  (Real.smul_iInf_of_nonneg (a := α) hα
                    (f := fun P : IntervalPartition a b => upperDarbouxSum f P)).symm
          _ = α * upperDarbouxIntegral f a b := by
                simp [upperDarbouxIntegral, sInf_range]
      have hEq_αf :
          lowerDarbouxIntegral (fun x => α * f x) a b =
            upperDarbouxIntegral (fun x => α * f x) a b := by
        calc
          lowerDarbouxIntegral (fun x => α * f x) a b =
              α * lowerDarbouxIntegral f a b := hLowerInt
          _ = α * upperDarbouxIntegral f a b := by
              simp [hEq_f]
          _ = upperDarbouxIntegral (fun x => α * f x) a b := by
              simp [hUpperInt]
      have hαf : RiemannIntegrableOn (fun x => α * f x) a b := ⟨hbound_αf, hEq_αf⟩
      refine ⟨hαf, ?_⟩
      simp [riemannIntegral, hLowerInt]
    · have hα' : α ≤ 0 := le_of_not_ge hα
      have lowerTag_mul_nonpos :
          ∀ (P : IntervalPartition a b) (i : Fin P.n),
            lowerTag (fun x => α * f x) P i = α * upperTag f P i := by
        intro P i
        have himage :
            (fun x => α * f x) '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ) =
              α • (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)) := by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩
            refine ⟨f x, ?_, by simp [smul_eq_mul]⟩
            exact ⟨x, hx, rfl⟩
          · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
            exact ⟨x, hx, rfl⟩
        calc
          lowerTag (fun x => α * f x) P i =
              sInf (α • (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ))) := by
                simp [lowerTag, himage]
          _ = α • sSup (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)) := by
                simpa using Real.sInf_smul_of_nonpos (a := α) hα'
                  (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ))
          _ = α * upperTag f P i := by
                rfl
      have upperTag_mul_nonpos :
          ∀ (P : IntervalPartition a b) (i : Fin P.n),
            upperTag (fun x => α * f x) P i = α * lowerTag f P i := by
        intro P i
        have himage :
            (fun x => α * f x) '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ) =
              α • (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)) := by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩
            refine ⟨f x, ?_, by simp [smul_eq_mul]⟩
            exact ⟨x, hx, rfl⟩
          · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
            exact ⟨x, hx, rfl⟩
        calc
          upperTag (fun x => α * f x) P i =
              sSup (α • (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ))) := by
                simp [upperTag, himage]
          _ = α • sInf (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)) := by
                exact Real.sSup_smul_of_nonpos (a := α) hα'
                  (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ))
          _ = α * lowerTag f P i := by
                rfl
      have lowerSum_mul_nonpos (P : IntervalPartition a b) :
          lowerDarbouxSum (fun x => α * f x) P = α * upperDarbouxSum f P := by
        classical
        calc
          lowerDarbouxSum (fun x => α * f x) P =
              ∑ i : Fin P.n, lowerTag (fun x => α * f x) P i * P.delta i := by
                rfl
          _ = ∑ i : Fin P.n, (α * upperTag f P i) * P.delta i := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                simp [lowerTag_mul_nonpos]
          _ = ∑ i : Fin P.n, α * (upperTag f P i * P.delta i) := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                simp [mul_assoc]
          _ = α * ∑ i : Fin P.n, upperTag f P i * P.delta i := by
                simpa using
                  (Finset.mul_sum (s := (Finset.univ : Finset (Fin P.n)))
                    (f := fun i => upperTag f P i * P.delta i) α).symm
          _ = α * upperDarbouxSum f P := by
                rfl
      have upperSum_mul_nonpos (P : IntervalPartition a b) :
          upperDarbouxSum (fun x => α * f x) P = α * lowerDarbouxSum f P := by
        classical
        calc
          upperDarbouxSum (fun x => α * f x) P =
              ∑ i : Fin P.n, upperTag (fun x => α * f x) P i * P.delta i := by
                rfl
          _ = ∑ i : Fin P.n, (α * lowerTag f P i) * P.delta i := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                simp [upperTag_mul_nonpos]
          _ = ∑ i : Fin P.n, α * (lowerTag f P i * P.delta i) := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                simp [mul_assoc]
          _ = α * ∑ i : Fin P.n, lowerTag f P i * P.delta i := by
                simpa using
                  (Finset.mul_sum (s := (Finset.univ : Finset (Fin P.n)))
                    (f := fun i => lowerTag f P i * P.delta i) α).symm
          _ = α * lowerDarbouxSum f P := by
                rfl
      have hLowerInt :
          lowerDarbouxIntegral (fun x => α * f x) a b =
            α * upperDarbouxIntegral f a b := by
        classical
        calc
          lowerDarbouxIntegral (fun x => α * f x) a b =
              iSup (fun P : IntervalPartition a b =>
                lowerDarbouxSum (fun x => α * f x) P) := by
                simp [lowerDarbouxIntegral, sSup_range]
          _ = iSup (fun P : IntervalPartition a b => α * upperDarbouxSum f P) := by
                refine iSup_congr ?_
                intro P
                simp [lowerSum_mul_nonpos]
          _ = α * iInf (fun P : IntervalPartition a b => upperDarbouxSum f P) := by
                simpa [smul_eq_mul] using
                  (Real.smul_iInf_of_nonpos (a := α) hα'
                    (f := fun P : IntervalPartition a b => upperDarbouxSum f P)).symm
          _ = α * upperDarbouxIntegral f a b := by
                change
                  α * iInf (fun P : IntervalPartition a b => upperDarbouxSum f P) =
                    α * sInf (Set.range (fun P : IntervalPartition a b => upperDarbouxSum f P))
                exact (congrArg (fun x => α * x)
                  (sInf_range (f := fun P : IntervalPartition a b => upperDarbouxSum f P))).symm
      have hUpperInt :
          upperDarbouxIntegral (fun x => α * f x) a b =
            α * lowerDarbouxIntegral f a b := by
        classical
        calc
          upperDarbouxIntegral (fun x => α * f x) a b =
              iInf (fun P : IntervalPartition a b =>
                upperDarbouxSum (fun x => α * f x) P) := by
                change
                  sInf (Set.range (fun P : IntervalPartition a b =>
                    upperDarbouxSum (fun x => α * f x) P)) =
                    iInf (fun P : IntervalPartition a b =>
                      upperDarbouxSum (fun x => α * f x) P)
                exact (sInf_range (f := fun P : IntervalPartition a b =>
                  upperDarbouxSum (fun x => α * f x) P))
          _ = iInf (fun P : IntervalPartition a b => α * lowerDarbouxSum f P) := by
                refine iInf_congr ?_
                intro P
                simp [upperSum_mul_nonpos]
          _ = α * iSup (fun P : IntervalPartition a b => lowerDarbouxSum f P) := by
                simpa [smul_eq_mul] using
                  (Real.smul_iSup_of_nonpos (a := α) hα'
                    (f := fun P : IntervalPartition a b => lowerDarbouxSum f P)).symm
          _ = α * lowerDarbouxIntegral f a b := by
                change
                  α * iSup (fun P : IntervalPartition a b => lowerDarbouxSum f P) =
                    α * sSup (Set.range (fun P : IntervalPartition a b => lowerDarbouxSum f P))
                exact (congrArg (fun x => α * x)
                  (sSup_range (f := fun P : IntervalPartition a b => lowerDarbouxSum f P))).symm
      have hEq_αf :
          lowerDarbouxIntegral (fun x => α * f x) a b =
            upperDarbouxIntegral (fun x => α * f x) a b := by
        calc
          lowerDarbouxIntegral (fun x => α * f x) a b =
              α * upperDarbouxIntegral f a b := hLowerInt
          _ = α * lowerDarbouxIntegral f a b := by
              simp [hEq_f.symm]
          _ = upperDarbouxIntegral (fun x => α * f x) a b := by
              simp [hUpperInt]
      have hαf : RiemannIntegrableOn (fun x => α * f x) a b := ⟨hbound_αf, hEq_αf⟩
      refine ⟨hαf, ?_⟩
      simp [riemannIntegral, hLowerInt, hEq_f]
  · obtain ⟨Mf, hMf⟩ := hf.1
    obtain ⟨Mg, hMg⟩ := hg.1
    have hEq_f := hf.2
    have hEq_g := hg.2
    have hbound : ∀ x ∈ Set.Icc a b, |f x + g x| ≤ Mf + Mg := by
      intro x hx
      exact (abs_add_le (f x) (g x)).trans (add_le_add (hMf x hx) (hMg x hx))
    obtain ⟨hupper, hlower⟩ := darbouxIntegral_add_le_add ⟨Mf, hMf⟩ ⟨Mg, hMg⟩
    have hlower_le_upper :
        lowerDarbouxIntegral (fun x => f x + g x) a b ≤
          upperDarbouxIntegral (fun x => f x + g x) a b := by
      by_cases hab : a ≤ b
      · exact (lower_upper_integral_bounds (m := -(Mf + Mg)) (M := Mf + Mg)
          hab (fun x hx => (abs_le.mp (hbound x hx)).1)
          (fun x hx => (abs_le.mp (hbound x hx)).2)).2.1
      · have hnoPartition (P : IntervalPartition a b) : False := by
          have h := P.mono.monotone (Fin.zero_le (Fin.last P.n))
          exact hab (by simpa [P.left_eq, P.right_eq, Fin.last] using h)
        have hno_lower :
            (Set.range (fun P : IntervalPartition a b =>
              lowerDarbouxSum (fun x => f x + g x) P)) = ∅ := by
          exact Set.eq_empty_iff_forall_notMem.mpr (by rintro _ ⟨P, rfl⟩; exact hnoPartition P)
        have hno_upper :
            (Set.range (fun P : IntervalPartition a b =>
              upperDarbouxSum (fun x => f x + g x) P)) = ∅ := by
          exact Set.eq_empty_iff_forall_notMem.mpr (by rintro _ ⟨P, rfl⟩; exact hnoPartition P)
        simp [lowerDarbouxIntegral, upperDarbouxIntegral, hno_lower, hno_upper]
    rw [← hEq_f, ← hEq_g] at hupper
    have hEq_fg := le_antisymm hlower_le_upper (hupper.trans hlower)
    have hfg : RiemannIntegrableOn (fun x => f x + g x) a b :=
      ⟨⟨Mf + Mg, hbound⟩, hEq_fg⟩
    refine ⟨hfg, ?_⟩
    simp only [riemannIntegral_eq_lowerDarbouxIntegral]
    exact le_antisymm (hlower_le_upper.trans hupper) hlower

/-- If `f` and `g` are bounded on `[a, b]` and `f x ≤ g x` throughout that
interval, then the lower Darboux integral of `f` is at most that of `g`, and
the same comparison holds for the upper Darboux integrals. -/
lemma darbouxIntegral_monotone {a b : ℝ} {f g : ℝ → ℝ}
    (hbound_f : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (hbound_g : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |g x| ≤ M)
    (hmono : ∀ x ∈ Set.Icc a b, f x ≤ g x) :
    lowerDarbouxIntegral f a b ≤ lowerDarbouxIntegral g a b ∧
      upperDarbouxIntegral f a b ≤ upperDarbouxIntegral g a b := by
  classical
  by_cases hab : a ≤ b
  · rcases hbound_f with ⟨Mf, hMf⟩
    rcases hbound_g with ⟨Mg, hMg⟩
    have hmin_f : ∀ x ∈ Set.Icc a b, -Mf ≤ f x := by
      intro x hx
      exact (abs_le.mp (hMf x hx)).1
    have hmax_f : ∀ x ∈ Set.Icc a b, f x ≤ Mf := by
      intro x hx
      exact (abs_le.mp (hMf x hx)).2
    have hmin_g : ∀ x ∈ Set.Icc a b, -Mg ≤ g x := by
      intro x hx
      exact (abs_le.mp (hMg x hx)).1
    have hmax_g : ∀ x ∈ Set.Icc a b, g x ≤ Mg := by
      intro x hx
      exact (abs_le.mp (hMg x hx)).2
    have subinterval_subset (P : IntervalPartition a b) (i : Fin P.n) :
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
    have lowerTag_le (P : IntervalPartition a b) (i : Fin P.n) :
        lowerTag f P i ≤ lowerTag g P i := by
      have hnonempty :
          (g '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)).Nonempty := by
        have hle : P.points (Fin.castSucc i) ≤ P.points i.succ :=
          le_of_lt (P.mono (Fin.castSucc_lt_succ (i := i)))
        refine ⟨g (P.points (Fin.castSucc i)), ?_⟩
        exact ⟨P.points (Fin.castSucc i), ⟨le_rfl, hle⟩, rfl⟩
      have hlow_f :
          ∀ x ∈ Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ),
            lowerTag f P i ≤ f x := by
        intro x hx
        have hbdd : BddBelow (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)) := by
          refine ⟨-Mf, ?_⟩
          intro y hy
          rcases hy with ⟨x', hx', rfl⟩
          exact hmin_f x' (subinterval_subset P i hx')
        have hxmem :
            f x ∈ f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ) :=
          ⟨x, hx, rfl⟩
        simpa [lowerTag] using (csInf_le hbdd hxmem)
      refine le_csInf hnonempty ?_
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact le_trans (hlow_f x hx) (hmono x (subinterval_subset P i hx))
    have upperTag_le (P : IntervalPartition a b) (i : Fin P.n) :
        upperTag f P i ≤ upperTag g P i := by
      have hnonempty :
          (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)).Nonempty := by
        have hle : P.points (Fin.castSucc i) ≤ P.points i.succ :=
          le_of_lt (P.mono (Fin.castSucc_lt_succ (i := i)))
        refine ⟨f (P.points (Fin.castSucc i)), ?_⟩
        exact ⟨P.points (Fin.castSucc i), ⟨le_rfl, hle⟩, rfl⟩
      have hupp_g :
          ∀ x ∈ Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ),
            f x ≤ upperTag g P i := by
        intro x hx
        have hbdd : BddAbove (g '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)) := by
          refine ⟨Mg, ?_⟩
          intro y hy
          rcases hy with ⟨x', hx', rfl⟩
          exact hmax_g x' (subinterval_subset P i hx')
        have hxmem :
            g x ∈ g '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ) :=
          ⟨x, hx, rfl⟩
        have hle : g x ≤ upperTag g P i := by
          simpa [upperTag] using (le_csSup hbdd hxmem)
        exact le_trans (hmono x (subinterval_subset P i hx)) hle
      refine csSup_le hnonempty ?_
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact hupp_g x hx
    have lowerSum_le (P : IntervalPartition a b) :
        lowerDarbouxSum f P ≤ lowerDarbouxSum g P := by
      have hdelta_nonneg (i : Fin P.n) : 0 ≤ P.delta i := by
        refine sub_nonneg.mpr ?_
        exact le_of_lt (P.mono (Fin.castSucc_lt_succ (i := i)))
      have hterm :
          ∀ i : Fin P.n, lowerTag f P i * P.delta i ≤ lowerTag g P i * P.delta i := by
        intro i
        exact mul_le_mul_of_nonneg_right (lowerTag_le P i) (hdelta_nonneg i)
      have hsum :
          (∑ i : Fin P.n, lowerTag f P i * P.delta i) ≤
            ∑ i : Fin P.n, lowerTag g P i * P.delta i := by
        refine Finset.sum_le_sum ?_
        intro i hi
        exact hterm i
      simpa [lowerDarbouxSum] using hsum
    have upperSum_le (P : IntervalPartition a b) :
        upperDarbouxSum f P ≤ upperDarbouxSum g P := by
      have hdelta_nonneg (i : Fin P.n) : 0 ≤ P.delta i := by
        refine sub_nonneg.mpr ?_
        exact le_of_lt (P.mono (Fin.castSucc_lt_succ (i := i)))
      have hterm :
          ∀ i : Fin P.n, upperTag f P i * P.delta i ≤ upperTag g P i * P.delta i := by
        intro i
        exact mul_le_mul_of_nonneg_right (upperTag_le P i) (hdelta_nonneg i)
      have hsum :
          (∑ i : Fin P.n, upperTag f P i * P.delta i) ≤
            ∑ i : Fin P.n, upperTag g P i * P.delta i := by
        refine Finset.sum_le_sum ?_
        intro i hi
        exact hterm i
      simpa [upperDarbouxSum] using hsum
    have hBddAbove_g :
        BddAbove (Set.range (fun P : IntervalPartition a b => lowerDarbouxSum g P)) := by
      refine ⟨Mg * (b - a), ?_⟩
      intro y hy
      rcases hy with ⟨P, rfl⟩
      have hsum :=
        lower_upper_sum_bounds (f := g) (a := a) (b := b) (m := -Mg) (M := Mg) hmin_g hmax_g P
      exact le_trans hsum.2.1 hsum.2.2
    have hBddBelow_f :
        BddBelow (Set.range (fun P : IntervalPartition a b => upperDarbouxSum f P)) := by
      refine ⟨(-Mf) * (b - a), ?_⟩
      intro y hy
      rcases hy with ⟨P, rfl⟩
      have hsum :=
        lower_upper_sum_bounds (f := f) (a := a) (b := b) (m := -Mf) (M := Mf) hmin_f hmax_f P
      exact le_trans hsum.1 hsum.2.1
    obtain ⟨P0⟩ := intervalPartition_nonempty (a := a) (b := b) hab
    have hnonempty_lower :
        (Set.range (fun P : IntervalPartition a b => lowerDarbouxSum f P)).Nonempty := by
      refine ⟨lowerDarbouxSum f P0, ?_⟩
      exact ⟨P0, rfl⟩
    have hnonempty_upper :
        (Set.range (fun P : IntervalPartition a b => upperDarbouxSum g P)).Nonempty := by
      refine ⟨upperDarbouxSum g P0, ?_⟩
      exact ⟨P0, rfl⟩
    have hlower : lowerDarbouxIntegral f a b ≤ lowerDarbouxIntegral g a b := by
      have hle :
          ∀ y ∈ Set.range (fun P : IntervalPartition a b => lowerDarbouxSum f P),
            y ≤ lowerDarbouxIntegral g a b := by
        intro y hy
        rcases hy with ⟨P, rfl⟩
        have hsum := lowerSum_le P
        have hmem :
            lowerDarbouxSum g P ∈
              Set.range (fun P : IntervalPartition a b => lowerDarbouxSum g P) := ⟨P, rfl⟩
        have hsup' :
            lowerDarbouxSum g P ≤
              sSup (Set.range (fun P : IntervalPartition a b => lowerDarbouxSum g P)) := by
          exact le_csSup hBddAbove_g hmem
        have hsup : lowerDarbouxSum g P ≤ lowerDarbouxIntegral g a b := by
          simpa [lowerDarbouxIntegral] using hsup'
        exact le_trans hsum hsup
      have hsup :
          sSup (Set.range (fun P : IntervalPartition a b => lowerDarbouxSum f P))
            ≤ lowerDarbouxIntegral g a b := csSup_le hnonempty_lower hle
      simpa [lowerDarbouxIntegral] using hsup
    have hupper : upperDarbouxIntegral f a b ≤ upperDarbouxIntegral g a b := by
      have hle :
          ∀ y ∈ Set.range (fun P : IntervalPartition a b => upperDarbouxSum g P),
            upperDarbouxIntegral f a b ≤ y := by
        intro y hy
        rcases hy with ⟨P, rfl⟩
        have hsum := upperSum_le P
        have hmem :
            upperDarbouxSum f P ∈
              Set.range (fun P : IntervalPartition a b => upperDarbouxSum f P) := ⟨P, rfl⟩
        have hinf' :
            sInf (Set.range (fun P : IntervalPartition a b => upperDarbouxSum f P))
              ≤ upperDarbouxSum f P := by
          exact csInf_le hBddBelow_f hmem
        have hinf : upperDarbouxIntegral f a b ≤ upperDarbouxSum f P := by
          simpa [upperDarbouxIntegral] using hinf'
        exact le_trans hinf hsum
      have hle_inf :
          upperDarbouxIntegral f a b ≤
            sInf (Set.range (fun P : IntervalPartition a b => upperDarbouxSum g P)) :=
        le_csInf hnonempty_upper hle
      simpa [upperDarbouxIntegral] using hle_inf
    exact ⟨hlower, hupper⟩
  · have hno_lower (f' : ℝ → ℝ) :
        (Set.range (fun P : IntervalPartition a b => lowerDarbouxSum f' P)) = ∅ := by
      ext y
      constructor
      · rintro ⟨P, rfl⟩
        have hmono : Monotone P.points := P.mono.monotone
        have h0 : P.points 0 ≤ P.points (Fin.last P.n) := hmono (Fin.zero_le _)
        have hPab : a ≤ b := by
          simpa [P.left_eq, P.right_eq, Fin.last] using h0
        exact (hab hPab).elim
      · intro hy
        cases hy
    have hno_upper (f' : ℝ → ℝ) :
        (Set.range (fun P : IntervalPartition a b => upperDarbouxSum f' P)) = ∅ := by
      ext y
      constructor
      · rintro ⟨P, rfl⟩
        have hmono : Monotone P.points := P.mono.monotone
        have h0 : P.points 0 ≤ P.points (Fin.last P.n) := hmono (Fin.zero_le _)
        have hPab : a ≤ b := by
          simpa [P.left_eq, P.right_eq, Fin.last] using h0
        exact (hab hPab).elim
      · intro hy
        cases hy
    have hlower : lowerDarbouxIntegral f a b ≤ lowerDarbouxIntegral g a b := by
      simp [lowerDarbouxIntegral, hno_lower]
    have hupper : upperDarbouxIntegral f a b ≤ upperDarbouxIntegral g a b := by
      simp [upperDarbouxIntegral, hno_upper]
    exact ⟨hlower, hupper⟩

/-- If `f` and `g` are Riemann integrable on `[a, b]` and `f x ≤ g x`
throughout that interval, then the Riemann integral of `f` is at most that of `g`. -/
lemma riemannIntegral_monotone {a b : ℝ} {f g : ℝ → ℝ}
    (hmono : ∀ x ∈ Set.Icc a b, f x ≤ g x)
    (hf : RiemannIntegrableOn f a b) (hg : RiemannIntegrableOn g a b) :
    riemannIntegral f a b hf ≤ riemannIntegral g a b hg := by
  simpa only [riemannIntegral_eq_lowerDarbouxIntegral] using
    (darbouxIntegral_monotone hf.1 hg.1 hmono).1

open Filter Topology

private theorem riemannIntegrableOn_of_lt {a b : ℝ} {f : ℝ → ℝ} (hba : b < a) :
    RiemannIntegrableOn f a b := by
  have hno (P : IntervalPartition a b) : False := by
    have hend := P.mono.monotone (Fin.zero_le (Fin.last P.n))
    exact hba.not_ge (by simpa [P.left_eq, P.right_eq, Fin.last] using hend)
  have range_empty (S : IntervalPartition a b → ℝ) : Set.range S = ∅ := by
    ext y
    simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
    rintro ⟨P, _⟩
    exact hno P
  refine ⟨⟨0, fun x hx => (hba.not_ge (hx.1.trans hx.2)).elim⟩, ?_⟩
  simp [lowerDarbouxIntegral, upperDarbouxIntegral, range_empty]

/-- A real-valued function continuous on a closed bounded interval is Riemann integrable there. -/
theorem ContinuousOn.riemannIntegrableOn {a b : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) :
    RiemannIntegrableOn f a b := by
  classical
  by_cases hab : a ≤ b
  · have hbound : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M := by
      simpa only [Real.norm_eq_abs] using isCompact_Icc.exists_bound_of_continuousOn hcont
    have hgap : ∀ ε > 0, ∃ P : IntervalPartition a b,
        upperDarbouxSum f P - lowerDarbouxSum f P < ε := by
      intro ε hε
      by_cases hlt : a < b
      · have hbapos : 0 < b - a := sub_pos.mpr hlt
        set ε' : ℝ := ε / 2 with hε'
        have hε'pos : 0 < ε' := by
          simpa [hε'] using (half_pos hε)
        have huc : UniformContinuousOn f (Set.Icc a b) := by
          simpa using (isCompact_Icc.uniformContinuousOn_of_continuous hcont)
        obtain ⟨δ, hδpos, hδ⟩ :=
          (Metric.uniformContinuousOn_iff.1 huc) (ε' / (b - a))
            (by exact div_pos hε'pos hbapos)
        obtain ⟨P, hdelta_lt⟩ := intervalPartition_small_delta hlt hδpos
        have hdelta_nonneg (i : Fin P.n) : 0 ≤ P.delta i := by
          refine sub_nonneg.mpr ?_
          exact le_of_lt (P.mono (Fin.castSucc_lt_succ (i := i)))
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
        have htag_gap (i : Fin P.n) :
            upperTag f P i - lowerTag f P i ≤ ε' / (b - a) := by
          set left := P.points (Fin.castSucc i)
          set right := P.points i.succ
          have hle_lr : left ≤ right := by
            have hlt_lr : left < right := P.mono (Fin.castSucc_lt_succ (i := i))
            exact le_of_lt hlt_lr
          have hcont_sub : ContinuousOn f (Set.Icc left right) := by
            refine hcont.mono ?_
            intro x hx
            exact hsub i (by simpa [left, right] using hx)
          obtain ⟨⟨y, hyI, hymin⟩, ⟨x, hxI, hxmax⟩⟩ :=
            IsCompact.exists_min_max_on isCompact_Icc (Set.nonempty_Icc.mpr hle_lr) hcont_sub
          have hupper : upperTag f P i = f x := by
            have hnonempty : (f '' Set.Icc left right).Nonempty := by
              exact ⟨f x, ⟨x, hxI, rfl⟩⟩
            have hbdd : BddAbove (f '' Set.Icc left right) := by
              refine ⟨f x, ?_⟩
              intro z hz
              rcases hz with ⟨z, hzI, rfl⟩
              exact hxmax z hzI
            have hle : upperTag f P i ≤ f x := by
              have hle' : sSup (f '' Set.Icc left right) ≤ f x := by
                refine csSup_le hnonempty ?_
                intro z hz
                rcases hz with ⟨z, hzI, rfl⟩
                exact hxmax z hzI
              simpa [upperTag, left, right] using hle'
            have hge : f x ≤ upperTag f P i := by
              have hge' : f x ≤ sSup (f '' Set.Icc left right) := by
                refine le_csSup hbdd ?_
                exact ⟨x, hxI, rfl⟩
              simpa [upperTag, left, right] using hge'
            exact le_antisymm hle hge
          have hlower : lowerTag f P i = f y := by
            have hnonempty : (f '' Set.Icc left right).Nonempty := by
              exact ⟨f y, ⟨y, hyI, rfl⟩⟩
            have hbdd : BddBelow (f '' Set.Icc left right) := by
              refine ⟨f y, ?_⟩
              intro z hz
              rcases hz with ⟨z, hzI, rfl⟩
              exact hymin z hzI
            have hle : f y ≤ lowerTag f P i := by
              have hle' : f y ≤ sInf (f '' Set.Icc left right) := by
                refine le_csInf hnonempty ?_
                intro z hz
                rcases hz with ⟨z, hzI, rfl⟩
                exact hymin z hzI
              simpa [lowerTag, left, right] using hle'
            have hge : lowerTag f P i ≤ f y := by
              have hge' : sInf (f '' Set.Icc left right) ≤ f y := by
                refine csInf_le hbdd ?_
                exact ⟨y, hyI, rfl⟩
              simpa [lowerTag, left, right] using hge'
            exact le_antisymm hge hle
          have hxmem : x ∈ Set.Icc a b := by
            exact hsub i (by simpa [left, right] using hxI)
          have hymem : y ∈ Set.Icc a b := by
            exact hsub i (by simpa [left, right] using hyI)
          have hxy_le : |x - y| ≤ P.delta i := by
            have h1 : x - y ≤ P.delta i := by
              have : x - y ≤ right - left := by linarith [hxI.2, hyI.1]
              simpa [IntervalPartition.delta, left, right] using this
            have h2 : y - x ≤ P.delta i := by
              have : y - x ≤ right - left := by linarith [hxI.1, hyI.2]
              simpa [IntervalPartition.delta, left, right] using this
            exact (abs_sub_le_iff).2 ⟨h1, h2⟩
          have hdist : dist x y < δ := by
            have hxy_lt : |x - y| < δ := lt_of_le_of_lt hxy_le (hdelta_lt i)
            simpa [Real.dist_eq] using hxy_lt
          have hfxfy : dist (f x) (f y) < ε' / (b - a) :=
            hδ x hxmem y hymem hdist
          have hfxfy' : |f x - f y| < ε' / (b - a) := by
            simpa [Real.dist_eq] using hfxfy
          have hle : f x - f y ≤ ε' / (b - a) := by
            have hle' : f x - f y ≤ |f x - f y| := by
              exact le_abs_self _
            exact le_trans hle' (le_of_lt hfxfy')
          simpa [hupper, hlower] using hle
        have hgap_le :
            upperDarbouxSum f P - lowerDarbouxSum f P ≤ ε' := by
          calc
            upperDarbouxSum f P - lowerDarbouxSum f P
                = ∑ i : Fin P.n,
                    (upperTag f P i * P.delta i - lowerTag f P i * P.delta i) := by
                      simp [upperDarbouxSum, lowerDarbouxSum, Finset.sum_sub_distrib]
            _ = ∑ i : Fin P.n, (upperTag f P i - lowerTag f P i) * P.delta i := by
                      refine Finset.sum_congr rfl ?_
                      intro i hi
                      ring
            _ ≤ ∑ i : Fin P.n, (ε' / (b - a)) * P.delta i := by
                      refine Finset.sum_le_sum ?_
                      intro i hi
                      exact mul_le_mul_of_nonneg_right (htag_gap i) (hdelta_nonneg i)
            _ = (ε' / (b - a)) * ∑ i : Fin P.n, P.delta i := by
                      simpa using
                        (Finset.mul_sum (s := Finset.univ)
                          (f := fun i : Fin P.n => P.delta i)
                          (a := ε' / (b - a))).symm
            _ = (ε' / (b - a)) * (b - a) := by
                      rw [P.sum_delta]
            _ = ε' := by
                      have hba_ne : (b - a) ≠ 0 := by linarith
                      field_simp [hba_ne]
        have hε'lt : ε' < ε := by
          have := half_lt_self hε
          simpa [hε'] using this
        refine ⟨P, lt_of_le_of_lt hgap_le hε'lt⟩
      · have hEq : a = b := le_antisymm hab (not_lt.mp hlt)
        subst hEq
        let P : IntervalPartition a a :=
          { n := 0
            points := fun _ => a
            mono := by
              refine (Fin.strictMono_iff_lt_succ (f := fun _ : Fin (0 + 1) => a)).2 ?_
              intro i
              exact (Fin.elim0 i)
            left_eq := by simp
            right_eq := by simp }
        have hgap0 : upperDarbouxSum f P - lowerDarbouxSum f P = 0 := by
          simp [upperDarbouxSum, lowerDarbouxSum, P]
        refine ⟨P, ?_⟩
        simpa [hgap0] using hε
    exact riemannIntegrable_of_upper_lower_gap hbound hgap
  · exact riemannIntegrableOn_of_lt (lt_of_not_ge hab)

/-- Let a real-valued function be bounded on `[a, b]` and Riemann integrable on
each strictly interior interval `[a_seq n, b_seq n]`. If the left endpoints
converge to `a` and the right endpoints converge to `b`, then the function is
Riemann integrable on `[a, b]` and the inner integrals converge to its integral there. -/
theorem riemannIntegral_tendsto_of_endpoints
    {a b : ℝ} {f : ℝ → ℝ} (hbound : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    {a_seq b_seq : ℕ → ℝ}
    (h_between : ∀ n, a < a_seq n ∧ a_seq n < b_seq n ∧ b_seq n < b)
    (ha : Tendsto a_seq atTop (𝓝 a)) (hb : Tendsto b_seq atTop (𝓝 b))
    (hf_seq : ∀ n, RiemannIntegrableOn f (a_seq n) (b_seq n)) :
    ∃ hf_ab : RiemannIntegrableOn f a b,
      Tendsto (fun n => riemannIntegral f (a_seq n) (b_seq n) (hf_seq n))
        atTop (𝓝 (riemannIntegral f a b hf_ab)) := by
  obtain ⟨M, hM⟩ := hbound
  have hab : a ≤ b := le_of_lt ((h_between 0).1.trans
    ((h_between 0).2.1.trans (h_between 0).2.2))
  have bounds {c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
      -M * (d - c) ≤ lowerDarbouxIntegral f c d ∧
        lowerDarbouxIntegral f c d ≤ upperDarbouxIntegral f c d ∧
        upperDarbouxIntegral f c d ≤ M * (d - c) :=
    lower_upper_integral_bounds hcd
      (fun x hx => (abs_le.mp (hM x ⟨hac.trans hx.1, hx.2.trans hdb⟩)).1)
      (fun x hx => (abs_le.mp (hM x ⟨hac.trans hx.1, hx.2.trans hdb⟩)).2)
  let error (n : ℕ) := M * ((a_seq n - a) + (b - b_seq n))
  have estimates (n : ℕ) :
      upperDarbouxIntegral f a b - error n ≤
        riemannIntegral f (a_seq n) (b_seq n) (hf_seq n) ∧
      riemannIntegral f (a_seq n) (b_seq n) (hf_seq n) ≤
        lowerDarbouxIntegral f a b + error n := by
    obtain ⟨ha_n, hab_n, hb_n⟩ := h_between n
    have split₁ := darbouxIntegral_add ha_n hab_n
      (f := f) ⟨M, fun x hx => hM x ⟨hx.1, hx.2.trans hb_n.le⟩⟩
    have split₂ := darbouxIntegral_add (ha_n.trans hab_n) hb_n ⟨M, hM⟩
    have left := bounds le_rfl ha_n.le (hab_n.trans hb_n).le
    have right := bounds (ha_n.trans hab_n).le hb_n.le le_rfl
    have mid := (hf_seq n).2
    rw [riemannIntegral_eq_lowerDarbouxIntegral, split₂.1, split₂.2, split₁.1, split₁.2]
    dsimp [error]
    constructor
    · linarith only [left.2.2, right.2.2, mid]
    · linarith only [left.1, right.1]
  have ha₀ : Tendsto (fun n => a_seq n - a) atTop (𝓝 0) := by
    simpa only [sub_self] using ha.sub_const a
  have hb₀ : Tendsto (fun n => b - b_seq n) atTop (𝓝 0) := by
    simpa only [sub_self] using hb.const_sub b
  have herror : Tendsto error atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (ha₀.add hb₀).const_mul M
  have hupper : Tendsto (fun n => upperDarbouxIntegral f a b - error n)
      atTop (𝓝 (upperDarbouxIntegral f a b)) := by
    simpa only [sub_zero] using herror.const_sub (upperDarbouxIntegral f a b)
  have hlower : Tendsto (fun n => lowerDarbouxIntegral f a b + error n)
      atTop (𝓝 (lowerDarbouxIntegral f a b)) := by
    simpa only [add_zero] using herror.const_add (lowerDarbouxIntegral f a b)
  have heq : lowerDarbouxIntegral f a b = upperDarbouxIntegral f a b :=
    le_antisymm (bounds le_rfl hab le_rfl).2.1
      (le_of_tendsto_of_tendsto' hupper hlower (fun n => (estimates n).1.trans (estimates n).2))
  have hf_ab : RiemannIntegrableOn f a b := ⟨⟨M, hM⟩, heq⟩
  refine ⟨hf_ab, ?_⟩
  have hlower' : Tendsto (fun n => lowerDarbouxIntegral f a b + error n)
      atTop (𝓝 (upperDarbouxIntegral f a b)) := by
    rwa [← heq]
  rw [riemannIntegral_eq_lowerDarbouxIntegral f a b hf_ab, heq]
  exact hupper.squeeze hlower' (fun n => (estimates n).1) (fun n => (estimates n).2)

/-- A real-valued function bounded on `[a, b]` and continuous at every point of
`(a, b)` is Riemann integrable on `[a, b]`. -/
theorem RiemannIntegrableOn.of_continuousAt_Ioo {a b : ℝ} {f : ℝ → ℝ}
    (hbound : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (hcont : ∀ x ∈ Set.Ioo a b, ContinuousAt f x) :
    RiemannIntegrableOn f a b := by
  classical
  by_cases hab : a ≤ b
  · by_cases hlt : a < b
    · let a_seq : ℕ → ℝ := fun n => a + (b - a) / ((n + 3 : ℕ) : ℝ)
      let b_seq : ℕ → ℝ := fun n => b - (b - a) / ((n + 3 : ℕ) : ℝ)
      have h_between :
          ∀ n, a < a_seq n ∧ a_seq n < b_seq n ∧ b_seq n < b := by
        intro n
        set d : ℝ := (b - a) / ((n + 3 : ℕ) : ℝ)
        have hpos : 0 < d := by
          have hpos_num : 0 < b - a := sub_pos.mpr hlt
          have hpos_den : 0 < ((n + 3 : ℕ) : ℝ) := by
            exact_mod_cast (Nat.succ_pos (n + 2))
          simpa [d] using (div_pos hpos_num hpos_den)
        have h2lt_nat : 2 < n + 3 := by
          have h0 : 0 < n + 1 := Nat.succ_pos n
          have h1 : 1 < n + 2 := Nat.succ_lt_succ h0
          exact Nat.succ_lt_succ h1
        have h2lt : (2 : ℝ) < ((n + 3 : ℕ) : ℝ) := by
          exact_mod_cast h2lt_nat
        have hdiv : (2 : ℝ) / ((n + 3 : ℕ) : ℝ) < 1 := by
          exact (div_lt_one (by exact_mod_cast (Nat.succ_pos (n + 2)))).2 h2lt
        have hmul :
            (2 : ℝ) / ((n + 3 : ℕ) : ℝ) * (b - a) < 1 * (b - a) :=
          mul_lt_mul_of_pos_right hdiv (sub_pos.mpr hlt)
        have h2d : 2 * d < b - a := by
          have hrewrite :
              (2 : ℝ) / ((n + 3 : ℕ) : ℝ) * (b - a) = 2 * d := by
            simp [d, div_eq_mul_inv, mul_comm, mul_left_comm]
          rw [← hrewrite]
          simpa only [one_mul] using hmul
        have ha_lt : a < a_seq n := by
          simpa [a_seq, d] using (lt_add_of_pos_right a hpos)
        have hb_lt : b_seq n < b := by
          simpa [b_seq, d] using (sub_lt_self b hpos)
        have hab_lt : a_seq n < b_seq n := by
          have : a + d < b - d := by linarith [h2d]
          simpa [a_seq, b_seq, d] using this
        exact ⟨ha_lt, hab_lt, hb_lt⟩
      have hdiv :
          Tendsto (fun n : ℕ => (b - a) / (n + 3 : ℕ)) atTop (𝓝 (0 : ℝ)) :=
        (tendsto_const_div_atTop_nhds_zero_nat (b - a)).comp (tendsto_add_atTop_nat 3)
      have ha : Tendsto a_seq atTop (𝓝 a) := by
        have hconst : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
        have h := hconst.add hdiv
        simpa [a_seq] using h
      have hb : Tendsto b_seq atTop (𝓝 b) := by
        have hconst : Tendsto (fun _ : ℕ => b) atTop (𝓝 b) := tendsto_const_nhds
        have hdiv' :
            Tendsto (fun n : ℕ => -((b - a) / (n + 3 : ℕ))) atTop (𝓝 (0 : ℝ)) := by
          simpa using hdiv.neg
        have h := hconst.add hdiv'
        simpa [b_seq, sub_eq_add_neg] using h
      have hf_seq : ∀ n, RiemannIntegrableOn f (a_seq n) (b_seq n) := by
        intro n
        have hcont_n : ContinuousOn f (Set.Icc (a_seq n) (b_seq n)) := by
          refine continuousOn_of_forall_continuousAt ?_
          intro x hx
          have hbn := h_between n
          have hxIoo : x ∈ Set.Ioo a b := by
            refine ⟨lt_of_lt_of_le hbn.1 hx.1, ?_⟩
            exact lt_of_le_of_lt hx.2 hbn.2.2
          exact hcont x hxIoo
        exact ContinuousOn.riemannIntegrableOn hcont_n
      obtain ⟨hf_ab, _⟩ :=
        riemannIntegral_tendsto_of_endpoints hbound h_between ha hb hf_seq
      exact hf_ab
    · have hEq : a = b := le_antisymm hab (not_lt.mp hlt)
      subst hEq
      rcases hbound with ⟨M, hM⟩
      have hmin : ∀ x ∈ Set.Icc a a, -M ≤ f x := by
        intro x hx
        exact (abs_le.mp (hM x hx)).1
      have hmax : ∀ x ∈ Set.Icc a a, f x ≤ M := by
        intro x hx
        exact (abs_le.mp (hM x hx)).2
      have hbounds :=
        lower_upper_integral_bounds (f := f) (a := a) (b := a) (m := -M) (M := M)
          (by rfl) hmin hmax
      have hle : lowerDarbouxIntegral f a a ≤ upperDarbouxIntegral f a a := hbounds.2.1
      have hge : upperDarbouxIntegral f a a ≤ lowerDarbouxIntegral f a a := by
        have hlow : 0 ≤ lowerDarbouxIntegral f a a := by simpa using hbounds.1
        have hupp : upperDarbouxIntegral f a a ≤ 0 := by simpa using hbounds.2.2
        linarith
      exact ⟨⟨M, hM⟩, le_antisymm hle hge⟩
  · exact riemannIntegrableOn_of_lt (lt_of_not_ge hab)

/-- A bounded real-valued function with only finitely many discontinuities on a
closed bounded interval is Riemann integrable there. -/
theorem RiemannIntegrableOn.of_finite_discontinuities {a b : ℝ} {f : ℝ → ℝ}
    (hbound : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (hfinite : ({x | x ∈ Set.Icc a b ∧ ¬ ContinuousAt f x}).Finite) :
    RiemannIntegrableOn f a b := by
  classical
  have hfinite_int :
      ({x | x ∈ Set.Ioo a b ∧ ¬ ContinuousAt f x}).Finite := by
    refine hfinite.subset ?_
    intro x hx
    exact ⟨⟨le_of_lt hx.1.1, le_of_lt hx.1.2⟩, hx.2⟩
  have aux :
      ∀ n : ℕ,
        ∀ {a b : ℝ} {f : ℝ → ℝ},
          (hbound : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M) →
          (hfinite : ({x | x ∈ Set.Ioo a b ∧ ¬ ContinuousAt f x}).Finite) →
          hfinite.toFinset.card = n →
          RiemannIntegrableOn f a b := by
    intro n
    refine
      Nat.strong_induction_on
        (p := fun n =>
          ∀ {a b : ℝ} {f : ℝ → ℝ},
            (hbound : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M) →
            (hfinite :
              ({x | x ∈ Set.Ioo a b ∧ ¬ ContinuousAt f x}).Finite) →
            hfinite.toFinset.card = n →
            RiemannIntegrableOn f a b)
        n ?_
    intro n ih a b f hbound hfinite hcard
    cases n with
    | zero =>
        have hempty : hfinite.toFinset = ∅ := Finset.card_eq_zero.mp hcard
        have hcont : ∀ x ∈ Set.Ioo a b, ContinuousAt f x := by
          intro x hx
          by_contra hnot
          have hx' : x ∈ hfinite.toFinset := (hfinite.mem_toFinset).2 ⟨hx, hnot⟩
          rw [hempty] at hx'
          simpa using hx'
        exact RiemannIntegrableOn.of_continuousAt_Ioo hbound hcont
    | succ n =>
        let D : Finset ℝ := hfinite.toFinset
        have hDcard : D.card = n + 1 := by
          simpa [D] using hcard
        have hD_nonempty : D.Nonempty := by
          apply Finset.card_pos.mp
          omega
        set c : ℝ := D.min' hD_nonempty with hc_def
        have hc_mem : c ∈ D := by
          simpa [c] using (Finset.min'_mem D hD_nonempty)
        have hcD : c ∈ Set.Ioo a b ∧ ¬ ContinuousAt f c := by
          have : c ∈ hfinite.toFinset := by simpa [D] using hc_mem
          exact (hfinite.mem_toFinset).1 this
        have hac : a < c := hcD.1.1
        have hcb : c < b := hcD.1.2
        have hmin : ∀ x ∈ D, c ≤ x := by
          have hmin' : c ∈ D ∧ ∀ x ∈ D, c ≤ x := by
            simpa [c] using
              (Finset.min'_eq_iff (s := D) (H := hD_nonempty) (a := c)).1 rfl
          exact hmin'.2
        have hcont_left : ∀ x ∈ Set.Ioo a c, ContinuousAt f x := by
          intro x hx
          by_contra hnot
          have hxIoo : x ∈ Set.Ioo a b := by
            exact ⟨hx.1, lt_trans hx.2 hcb⟩
          have hxD : x ∈ D := by
            have hxset : x ∈ {x | x ∈ Set.Ioo a b ∧ ¬ ContinuousAt f x} :=
              ⟨hxIoo, hnot⟩
            have : x ∈ hfinite.toFinset := (hfinite.mem_toFinset).2 hxset
            simpa [D] using this
          have hxle : c ≤ x := hmin x hxD
          exact (not_lt_of_ge hxle hx.2)
        rcases hbound with ⟨M, hM⟩
        have hbound_left : ∃ M : ℝ, ∀ x ∈ Set.Icc a c, |f x| ≤ M := by
          refine ⟨M, ?_⟩
          intro x hx
          exact hM x ⟨hx.1, le_trans hx.2 (le_of_lt hcb)⟩
        have hf_ac : RiemannIntegrableOn f a c :=
          RiemannIntegrableOn.of_continuousAt_Ioo hbound_left hcont_left
        have hbound_right : ∃ M : ℝ, ∀ x ∈ Set.Icc c b, |f x| ≤ M := by
          refine ⟨M, ?_⟩
          intro x hx
          exact hM x ⟨le_trans (le_of_lt hac) hx.1, hx.2⟩
        have hfinite_right :
            ({x | x ∈ Set.Ioo c b ∧ ¬ ContinuousAt f x}).Finite := by
          refine hfinite.subset ?_
          intro x hx
          exact ⟨⟨lt_trans hac hx.1.1, hx.1.2⟩, hx.2⟩
        have hsubset : hfinite_right.toFinset ⊆ D := by
          intro x hx
          have hxset :
              x ∈ {x | x ∈ Set.Ioo c b ∧ ¬ ContinuousAt f x} :=
            (hfinite_right.mem_toFinset).1 hx
          have hxab : x ∈ Set.Ioo a b := ⟨lt_trans hac hxset.1.1, hxset.1.2⟩
          have hxset' :
              x ∈ {x | x ∈ Set.Ioo a b ∧ ¬ ContinuousAt f x} :=
            ⟨hxab, hxset.2⟩
          have : x ∈ hfinite.toFinset := (hfinite.mem_toFinset).2 hxset'
          simpa [D] using this
        have hc_not_right : c ∉ hfinite_right.toFinset := by
          intro hc'
          have hcset :
              c ∈ {x | x ∈ Set.Ioo c b ∧ ¬ ContinuousAt f x} :=
            (hfinite_right.mem_toFinset).1 hc'
          exact (lt_irrefl _ hcset.1.1)
        have hsubset' : hfinite_right.toFinset ⊂ D := by
          refine Finset.ssubset_iff_subset_ne.2 ?_
          refine ⟨hsubset, ?_⟩
          intro hEq
          have : c ∈ hfinite_right.toFinset := by
            rw [hEq]
            exact hc_mem
          exact hc_not_right this
        have hcard_lt : hfinite_right.toFinset.card < D.card :=
          Finset.card_lt_card hsubset'
        have hf_cb : RiemannIntegrableOn f c b :=
          ih (m := hfinite_right.toFinset.card)
            (by
              calc
                hfinite_right.toFinset.card < D.card := hcard_lt
                _ = n + 1 := hDcard)
            (a := c) (b := b) (f := f) hbound_right hfinite_right rfl
        exact (riemannIntegrableOn_interval_split hac hcb).2 ⟨hf_ac, hf_cb⟩
  exact aux (hfinite_int.toFinset.card) (a := a) (b := b) (f := f) hbound hfinite_int rfl

/-- If two functions agree on `Set.Icc a b`, they are simultaneously
Riemann integrable and have the same integral. -/
theorem riemannIntegral_congr_on_Icc {a b : ℝ} {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ Set.Icc a b, g x = f x)
    (hf : RiemannIntegrableOn f a b) :
    ∃ hg : RiemannIntegrableOn g a b,
      riemannIntegral g a b hg = riemannIntegral f a b hf := by
  have hbound : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |g x| ≤ M := by
    obtain ⟨M, hM⟩ := hf.1
    exact ⟨M, fun x hx => by simpa only [hfg x hx] using hM x hx⟩
  have hle := darbouxIntegral_monotone hbound hf.1 (fun x hx => (hfg x hx).le)
  have hge := darbouxIntegral_monotone hf.1 hbound (fun x hx => (hfg x hx).ge)
  have hlower := le_antisymm hle.1 hge.1
  have hupper := le_antisymm hle.2 hge.2
  have hg : RiemannIntegrableOn g a b := ⟨hbound, hlower.trans (hf.2.trans hupper.symm)⟩
  exact ⟨hg, by simpa only [riemannIntegral_eq_lowerDarbouxIntegral] using hlower⟩

/-- A function vanishing on a closed interval with ordered endpoints is Riemann integrable there
with integral zero. -/
lemma riemannIntegral_eq_zero_of_zero_on_Icc {a b : ℝ} {h : ℝ → ℝ}
    (hab : a ≤ b) (hzero : ∀ x ∈ Set.Icc a b, h x = 0) :
    ∃ hh : RiemannIntegrableOn h a b, riemannIntegral h a b hh = 0 := by
  classical
  obtain ⟨h0, h0eq⟩ := constant_function_riemannIntegral 0 a b hab
  obtain ⟨hh, hEq⟩ :=
    riemannIntegral_congr_on_Icc (a := a) (b := b) (f := fun _ : ℝ => 0) (g := h) hzero h0
  refine ⟨hh, ?_⟩
  simpa [h0eq] using hEq

/-- If `h` vanishes on a subinterval, its upper/lower tags are zero. -/
lemma upperTag_lowerTag_eq_zero_of_eq_zero {a b : ℝ} {h : ℝ → ℝ}
    (P : IntervalPartition a b) (i : Fin P.n)
    (hzero : ∀ x ∈ Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ), h x = 0) :
    upperTag h P i = 0 ∧ lowerTag h P i = 0 := by
  have himage :
      h '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ) = {0} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp [hzero x hx]
    · intro hy
      have : y = 0 := by simpa using hy
      subst this
      refine ⟨P.points (Fin.castSucc i), ?_, ?_⟩
      · exact ⟨le_rfl, le_of_lt (P.mono (Fin.castSucc_lt_succ (i := i)))⟩
      · have hx :
            P.points (Fin.castSucc i) ∈
              Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ) := by
          exact ⟨le_rfl, le_of_lt (P.mono (Fin.castSucc_lt_succ (i := i)))⟩
        simp [hzero _ hx]
  constructor <;> simp [upperTag, lowerTag, himage]

/-- On a degenerate interval, the upper/lower Darboux gap is zero. -/
private lemma upper_lower_gap_degenerate_interval {a : ℝ} {h : ℝ → ℝ} :
    ∀ ε > 0, ∃ P : IntervalPartition a a,
      upperDarbouxSum h P - lowerDarbouxSum h P < ε := by
  intro ε hε
  classical
  let P : IntervalPartition a a :=
    { n := 0
      points := fun _ => a
      mono := by
        simpa using (Subsingleton.strictMono (f := fun _ : Fin 1 => a))
      left_eq := rfl
      right_eq := by simp }
  have hgap0 : upperDarbouxSum h P - lowerDarbouxSum h P = 0 := by
    simp [upperDarbouxSum, lowerDarbouxSum, P]
  exact ⟨P, by simpa [hgap0] using hε⟩

/-- A function bounded in absolute value by `M` and vanishing off the left endpoint
of a nondegenerate closed interval admits arbitrarily small Darboux sum gaps. -/
private lemma upper_lower_gap_left_endpoint {a b c : ℝ} {h : ℝ → ℝ} {M : ℝ}
    (hc : c ∈ Set.Icc a b) (hz : ∀ x ∈ Set.Icc a b \ {c}, h x = 0)
    (hM : ∀ x ∈ Set.Icc a b, |h x| ≤ M) (hhc : h c ≠ 0)
    (hca : c = a) (hlt : a < b) :
    ∀ ε > 0, ∃ P : IntervalPartition a b,
      upperDarbouxSum h P - lowerDarbouxSum h P < ε := by
  classical
  have hmin : ∀ x ∈ Set.Icc a b, -M ≤ h x := by
    intro x hx
    exact (abs_le.mp (hM x hx)).1
  have hmax : ∀ x ∈ Set.Icc a b, h x ≤ M := by
    intro x hx
    exact (abs_le.mp (hM x hx)).2
  intro ε hε
  let δ : ℝ := min ((b - a) / 2) (ε / (4 * M))
  have hδpos : 0 < δ := by
    have h1 : 0 < (b - a) / 2 := by linarith
    have h2 : 0 < ε / (4 * M) := by
      have hMpos : 0 < M := by
        have hcpos : 0 < |h c| := abs_pos.mpr hhc
        have hle : |h c| ≤ M := hM c hc
        exact lt_of_lt_of_le hcpos hle
      exact div_pos hε (by nlinarith [hMpos])
    exact (lt_min_iff.mpr ⟨h1, h2⟩)
  have hδ_le : δ ≤ ε / (4 * M) := by
    exact min_le_right _ _
  have hδ_lt : a + δ < b := by
    have hδ_le' : δ ≤ (b - a) / 2 := min_le_left _ _
    linarith
  let P : IntervalPartition a b :=
    { n := 2
      points := ![a, a + δ, b]
      mono := by
        refine (Fin.strictMono_iff_lt_succ (f := ![a, a + δ, b])).2 ?_
        intro i
        fin_cases i <;> simp [hδpos, hδ_lt]
      left_eq := by simp
      right_eq := by simp }
  have hzero_right : ∀ x ∈ Set.Icc (a + δ) b, h x = 0 := by
    intro x hx
    have hxne : x ≠ c := by
      have hxgt : a + δ ≤ x := hx.1
      have hxne' : x ≠ a := by
        intro hx'
        have : a + δ ≤ a := by simpa [hx'] using hxgt
        linarith [hδpos]
      simpa [hca] using hxne'
    have hxIcc : x ∈ Set.Icc a b := ⟨le_trans (by linarith [hδpos]) hx.1, hx.2⟩
    have hx' : x ∈ Set.Icc a b \ {c} := by
      refine ⟨hxIcc, ?_⟩
      simpa [Set.mem_singleton_iff] using hxne
    exact hz x hx'
  have htag_right :
      upperTag h P ⟨1, by simp [P]⟩ = 0 ∧
        lowerTag h P ⟨1, by simp [P]⟩ = 0 := by
    exact upperTag_lowerTag_eq_zero_of_eq_zero P ⟨1, by simp [P]⟩
      (fun x hx => hzero_right x (by simpa [P] using hx))
  have hdelta0 : P.delta ⟨0, by simp [P]⟩ = δ := by
    simp [IntervalPartition.delta, P]
  have hgap0 :
      upperDarbouxSum h P - lowerDarbouxSum h P ≤ 2 * M * δ := by
    have htag0 :
        upperTag h P ⟨0, by simp [P]⟩ - lowerTag h P ⟨0, by simp [P]⟩ ≤ 2 * M := by
      exact upperTag_sub_lowerTag_le_two_mul (P := P) (i := ⟨0, by simp [P]⟩) hmin hmax
    have hP : P.n = 2 := rfl
    have hgap := upperDarbouxSum_sub_lowerDarbouxSum_le_of_tags_eq_off
      P (⟨0, by simp [P]⟩ : Fin P.n) (by
        intro j hj
        have hjne : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
        have hjlt := j.isLt
        have hj' : j = (⟨1, by simp [P]⟩ : Fin P.n) := by
          apply Fin.ext
          change (j : ℕ) = 1
          omega
        rw [hj', htag_right.1, htag_right.2]) htag0
    simpa only [hdelta0] using hgap
  have hgap' : upperDarbouxSum h P - lowerDarbouxSum h P < ε := by
    have hMpos : 0 < M := by
      have hcpos : 0 < |h c| := abs_pos.mpr hhc
      have hle : |h c| ≤ M := hM c hc
      exact lt_of_lt_of_le hcpos hle
    have hscaled := (le_div_iff₀ (show 0 < 4 * M by linarith)).mp hδ_le
    nlinarith only [hscaled, hgap0, hε]
  exact ⟨P, hgap'⟩

/-- A function bounded in absolute value by `M` and vanishing off the right endpoint
of a nondegenerate closed interval admits arbitrarily small Darboux sum gaps. -/
private lemma upper_lower_gap_right_endpoint {a b c : ℝ} {h : ℝ → ℝ} {M : ℝ}
    (hc : c ∈ Set.Icc a b) (hz : ∀ x ∈ Set.Icc a b \ {c}, h x = 0)
    (hM : ∀ x ∈ Set.Icc a b, |h x| ≤ M) (hhc : h c ≠ 0)
    (hcb : c = b) (hlt : a < b) :
    ∀ ε > 0, ∃ P : IntervalPartition a b,
      upperDarbouxSum h P - lowerDarbouxSum h P < ε := by
  classical
  have hmin : ∀ x ∈ Set.Icc a b, -M ≤ h x := by
    intro x hx
    exact (abs_le.mp (hM x hx)).1
  have hmax : ∀ x ∈ Set.Icc a b, h x ≤ M := by
    intro x hx
    exact (abs_le.mp (hM x hx)).2
  intro ε hε
  let δ : ℝ := min ((b - a) / 2) (ε / (4 * M))
  have hδpos : 0 < δ := by
    have h1 : 0 < (b - a) / 2 := by linarith
    have h2 : 0 < ε / (4 * M) := by
      have hMpos : 0 < M := by
        have hcpos : 0 < |h c| := abs_pos.mpr hhc
        have hle : |h c| ≤ M := hM c hc
        exact lt_of_lt_of_le hcpos hle
      exact div_pos hε (by nlinarith [hMpos])
    exact (lt_min_iff.mpr ⟨h1, h2⟩)
  have hδ_le : δ ≤ ε / (4 * M) := by
    exact min_le_right _ _
  have hδ_lt : a < b - δ := by
    have hδ_le' : δ ≤ (b - a) / 2 := min_le_left _ _
    linarith
  let P : IntervalPartition a b :=
    { n := 2
      points := ![a, b - δ, b]
      mono := by
        refine (Fin.strictMono_iff_lt_succ (f := ![a, b - δ, b])).2 ?_
        intro i
        fin_cases i <;> simp [hδpos, hδ_lt]
      left_eq := by simp
      right_eq := by simp }
  have hzero_left : ∀ x ∈ Set.Icc a (b - δ), h x = 0 := by
    intro x hx
    have hxne : x ≠ c := by
      have hxlt : x < b := lt_of_le_of_lt hx.2 (by linarith)
      simpa [hcb] using ne_of_lt hxlt
    have hxIcc : x ∈ Set.Icc a b := ⟨hx.1, le_trans hx.2 (by linarith)⟩
    have hx' : x ∈ Set.Icc a b \ {c} := by
      refine ⟨hxIcc, ?_⟩
      simpa [Set.mem_singleton_iff] using hxne
    exact hz x hx'
  have htag_left :
      upperTag h P ⟨0, by simp [P]⟩ = 0 ∧
        lowerTag h P ⟨0, by simp [P]⟩ = 0 := by
    exact upperTag_lowerTag_eq_zero_of_eq_zero P ⟨0, by simp [P]⟩
      (fun x hx => hzero_left x (by simpa [P] using hx))
  have hdelta1 : P.delta ⟨1, by simp [P]⟩ = δ := by
    simp [IntervalPartition.delta, P]
  have hgap0 :
      upperDarbouxSum h P - lowerDarbouxSum h P ≤ 2 * M * δ := by
    have htag1 :
        upperTag h P ⟨1, by simp [P]⟩ - lowerTag h P ⟨1, by simp [P]⟩ ≤ 2 * M := by
      exact upperTag_sub_lowerTag_le_two_mul (P := P) (i := ⟨1, by simp [P]⟩) hmin hmax
    have hP : P.n = 2 := rfl
    have hgap := upperDarbouxSum_sub_lowerDarbouxSum_le_of_tags_eq_off
      P (⟨1, by simp [P]⟩ : Fin P.n) (by
        intro j hj
        have hjne : (j : ℕ) ≠ 1 := fun h => hj (Fin.ext h)
        have hjlt := j.isLt
        have hj' : j = (⟨0, by simp [P]⟩ : Fin P.n) := by
          apply Fin.ext
          change (j : ℕ) = 0
          omega
        rw [hj', htag_left.1, htag_left.2]) htag1
    simpa only [hdelta1] using hgap
  have hgap' : upperDarbouxSum h P - lowerDarbouxSum h P < ε := by
    have hMpos : 0 < M := by
      have hcpos : 0 < |h c| := abs_pos.mpr hhc
      have hle : |h c| ≤ M := hM c hc
      exact lt_of_lt_of_le hcpos hle
    have hscaled := (le_div_iff₀ (show 0 < 4 * M by linarith)).mp hδ_le
    nlinarith only [hscaled, hgap0, hε]
  exact ⟨P, hgap'⟩

/-- For `a < c < b` and positive `M` and `ε`, there is a positive radius `δ` at most
`ε / (8 * M)` whose endpoints `c - δ` and `c + δ` both lie strictly between `a` and `b`. -/
private lemma upper_lower_gap_middle_delta {a b c M ε : ℝ}
    (hMpos : 0 < M) (hca' : a < c) (hcb' : c < b) (hε : 0 < ε) :
    ∃ δ > 0,
      δ ≤ ε / (8 * M) ∧
      a < c - δ ∧ c - δ < c ∧ c < c + δ ∧ c + δ < b := by
  let δ : ℝ :=
    min ((c - a) / 2) (min ((b - c) / 2) (ε / (8 * M)))
  have hδpos : 0 < δ := by
    have h1 : 0 < (c - a) / 2 := by linarith [hca']
    have h2 : 0 < (b - c) / 2 := by linarith [hcb']
    have h3 : 0 < ε / (8 * M) := by
      exact div_pos hε (by nlinarith [hMpos])
    exact (lt_min_iff.mpr ⟨h1, (lt_min_iff.mpr ⟨h2, h3⟩)⟩)
  have hδ_eps : δ ≤ ε / (8 * M) := by
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hδ_left : δ ≤ (c - a) / 2 := min_le_left _ _
  have hδ_right : δ ≤ (b - c) / 2 := by
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hleft_lt : a < c - δ := by linarith [hδ_left, hca']
  have hright_lt : c - δ < c := by linarith [hδpos]
  have hmid_lt : c < c + δ := by linarith [hδpos]
  have hright2_lt : c + δ < b := by linarith [hδ_right, hcb']
  exact ⟨δ, hδpos, hδ_eps, hleft_lt, hright_lt, hmid_lt, hright2_lt⟩

/-- If `h` vanishes on `[a, b]` off `c` and `c - δ < c < b`, then `h` vanishes on
`[a, c - δ]`. -/
private lemma upper_lower_gap_middle_zero_left {a b c δ : ℝ} {h : ℝ → ℝ}
    (hz : ∀ x ∈ Set.Icc a b \ {c}, h x = 0)
    (hright_lt : c - δ < c) (hcb' : c < b) :
    ∀ x ∈ Set.Icc a (c - δ), h x = 0 := by
  intro x hx
  have hxne : x ≠ c := by
    have hxlt : x < c := lt_of_le_of_lt hx.2 hright_lt
    exact ne_of_lt hxlt
  have hxIcc : x ∈ Set.Icc a b := by
    refine ⟨hx.1, le_trans hx.2 (le_of_lt (lt_trans hright_lt hcb'))⟩
  have hx' : x ∈ Set.Icc a b \ {c} := by
    refine ⟨hxIcc, ?_⟩
    simpa [Set.mem_singleton_iff] using hxne
  exact hz x hx'

/-- If `h` vanishes on `[a, b]` off `c` and `a < c < c + δ`, then `h` vanishes on
`[c + δ, b]`. -/
private lemma upper_lower_gap_middle_zero_right {a b c δ : ℝ} {h : ℝ → ℝ}
    (hz : ∀ x ∈ Set.Icc a b \ {c}, h x = 0)
    (hca' : a < c) (hmid_lt : c < c + δ) :
    ∀ x ∈ Set.Icc (c + δ) b, h x = 0 := by
  intro x hx
  have hxne : x ≠ c := by
    intro hx'
    have : c + δ ≤ c := by simpa [hx'] using hx.1
    linarith [hmid_lt]
  have hxIcc : x ∈ Set.Icc a b := by
    refine ⟨?_, hx.2⟩
    have hca : a ≤ c := le_of_lt hca'
    have hccδ : c ≤ c + δ := le_of_lt hmid_lt
    exact le_trans hca (le_trans hccδ hx.1)
  have hx' : x ∈ Set.Icc a b \ {c} := by
    refine ⟨hxIcc, ?_⟩
    simpa [Set.mem_singleton_iff] using hxne
  exact hz x hx'

/-- Appending partitions of `[a, c]` and `[c, b]` with Darboux sum gaps at most
`2 * M * δ` gives a partition of `[a, b]` with gap at most `4 * M * δ`. -/
private lemma upper_lower_gap_append_gap {a b c : ℝ} {h : ℝ → ℝ} {M δ : ℝ}
    (P1 : IntervalPartition a c) (P2 : IntervalPartition c b)
    (hgap1 : upperDarbouxSum h P1 - lowerDarbouxSum h P1 ≤ 2 * M * δ)
    (hgap2 : upperDarbouxSum h P2 - lowerDarbouxSum h P2 ≤ 2 * M * δ) :
    ∃ P : IntervalPartition a b,
      upperDarbouxSum h P - lowerDarbouxSum h P ≤ 4 * M * δ := by
  rcases intervalPartition_append (f := h) P1 P2 with ⟨P, _, hsum_lower, hsum_upper⟩
  have hsum_upper' :
      upperDarbouxSum h P = upperDarbouxSum h P1 + upperDarbouxSum h P2 := hsum_upper
  have hsum_lower' :
      lowerDarbouxSum h P = lowerDarbouxSum h P1 + lowerDarbouxSum h P2 := hsum_lower
  have hgapP :
      upperDarbouxSum h P - lowerDarbouxSum h P ≤ 4 * M * δ := by
    calc
      upperDarbouxSum h P - lowerDarbouxSum h P
          = (upperDarbouxSum h P1 - lowerDarbouxSum h P1) +
              (upperDarbouxSum h P2 - lowerDarbouxSum h P2) := by
                simp [hsum_upper', hsum_lower', sub_eq_add_neg, add_comm, add_left_comm,
                  add_assoc]
      _ ≤ 2 * M * δ + 2 * M * δ := add_le_add hgap1 hgap2
      _ = 4 * M * δ := by ring
  exact ⟨P, hgapP⟩

/-- A function bounded in absolute value by `M` and vanishing on `[a, b]` except at
a point `c` strictly between `a` and `b` admits arbitrarily small Darboux sum gaps. -/
private lemma upper_lower_gap_middle {a b c : ℝ} {h : ℝ → ℝ} {M : ℝ}
    (hz : ∀ x ∈ Set.Icc a b \ {c}, h x = 0) (hM : ∀ x ∈ Set.Icc a b, |h x| ≤ M)
    (hhc : h c ≠ 0) (hca' : a < c) (hcb' : c < b) :
    ∀ ε > 0, ∃ P : IntervalPartition a b,
      upperDarbouxSum h P - lowerDarbouxSum h P < ε := by
  classical
  have hc : c ∈ Set.Icc a b := ⟨le_of_lt hca', le_of_lt hcb'⟩
  have hmin : ∀ x ∈ Set.Icc a b, -M ≤ h x := by
    intro x hx
    exact (abs_le.mp (hM x hx)).1
  have hmax : ∀ x ∈ Set.Icc a b, h x ≤ M := by
    intro x hx
    exact (abs_le.mp (hM x hx)).2
  have hmin_ac : ∀ x ∈ Set.Icc a c, -M ≤ h x := by
    intro x hx
    exact hmin x ⟨hx.1, le_trans hx.2 (le_of_lt hcb')⟩
  have hmax_ac : ∀ x ∈ Set.Icc a c, h x ≤ M := by
    intro x hx
    exact hmax x ⟨hx.1, le_trans hx.2 (le_of_lt hcb')⟩
  have hmin_cb : ∀ x ∈ Set.Icc c b, -M ≤ h x := by
    intro x hx
    exact hmin x ⟨le_trans (le_of_lt hca') hx.1, hx.2⟩
  have hmax_cb : ∀ x ∈ Set.Icc c b, h x ≤ M := by
    intro x hx
    exact hmax x ⟨le_trans (le_of_lt hca') hx.1, hx.2⟩
  intro ε hε
  have hMpos : 0 < M := by
    have hcpos : 0 < |h c| := abs_pos.mpr hhc
    have hle : |h c| ≤ M := hM c hc
    exact lt_of_lt_of_le hcpos hle
  obtain ⟨δ, hδpos, hδ_eps, hleft_lt, hright_lt, hmid_lt, hright2_lt⟩ :=
    upper_lower_gap_middle_delta (M := M) (ε := ε) hMpos hca' hcb' hε
  let P1 : IntervalPartition a c :=
    { n := 2
      points := ![a, c - δ, c]
      mono := by
        refine (Fin.strictMono_iff_lt_succ (f := ![a, c - δ, c])).2 ?_
        intro i
        fin_cases i <;> simp [hleft_lt, hright_lt]
      left_eq := by simp
      right_eq := by simp }
  let P2 : IntervalPartition c b :=
    { n := 2
      points := ![c, c + δ, b]
      mono := by
        refine (Fin.strictMono_iff_lt_succ (f := ![c, c + δ, b])).2 ?_
        intro i
        fin_cases i <;> simp [hmid_lt, hright2_lt]
      left_eq := by simp
      right_eq := by simp }
  have hzero_left : ∀ x ∈ Set.Icc a (c - δ), h x = 0 :=
    upper_lower_gap_middle_zero_left (a := a) (b := b) (c := c) (δ := δ) (h := h)
      hz hright_lt hcb'
  have hzero_right : ∀ x ∈ Set.Icc (c + δ) b, h x = 0 :=
    upper_lower_gap_middle_zero_right (a := a) (b := b) (c := c) (δ := δ) (h := h)
      hz hca' hmid_lt
  have htag_left :
      upperTag h P1 ⟨0, by simp [P1]⟩ = 0 ∧
        lowerTag h P1 ⟨0, by simp [P1]⟩ = 0 := by
    refine upperTag_lowerTag_eq_zero_of_eq_zero (P := P1) (i := ⟨0, by simp [P1]⟩) ?_
    intro x hx
    have hx' : x ∈ Set.Icc a (c - δ) := by simpa [P1] using hx
    exact hzero_left x hx'
  have htag_right :
      upperTag h P2 ⟨1, by simp [P2]⟩ = 0 ∧
        lowerTag h P2 ⟨1, by simp [P2]⟩ = 0 := by
    refine upperTag_lowerTag_eq_zero_of_eq_zero (P := P2) (i := ⟨1, by simp [P2]⟩) ?_
    intro x hx
    have hx' : x ∈ Set.Icc (c + δ) b := by simpa [P2] using hx
    exact hzero_right x hx'
  have hdelta1 : P1.delta ⟨1, by simp [P1]⟩ = δ := by
    simp [IntervalPartition.delta, P1]
  have hdelta2 : P2.delta ⟨0, by simp [P2]⟩ = δ := by
    simp [IntervalPartition.delta, P2]
  have hgap1 :
      upperDarbouxSum h P1 - lowerDarbouxSum h P1 ≤ 2 * M * δ := by
    have htag1 :
        upperTag h P1 ⟨1, by simp [P1]⟩ - lowerTag h P1 ⟨1, by simp [P1]⟩ ≤ 2 * M := by
      exact upperTag_sub_lowerTag_le_two_mul (P := P1) (i := ⟨1, by simp [P1]⟩) hmin_ac hmax_ac
    have hP : P1.n = 2 := rfl
    have hgap := upperDarbouxSum_sub_lowerDarbouxSum_le_of_tags_eq_off
      P1 (⟨1, by simp [P1]⟩ : Fin P1.n) (by
        intro j hj
        have hjne : (j : ℕ) ≠ 1 := fun h => hj (Fin.ext h)
        have hjlt := j.isLt
        have hj' : j = (⟨0, by simp [P1]⟩ : Fin P1.n) := by
          apply Fin.ext
          change (j : ℕ) = 0
          omega
        rw [hj', htag_left.1, htag_left.2]) htag1
    simpa only [hdelta1] using hgap
  have hgap2 :
      upperDarbouxSum h P2 - lowerDarbouxSum h P2 ≤ 2 * M * δ := by
    have htag0 :
        upperTag h P2 ⟨0, by simp [P2]⟩ - lowerTag h P2 ⟨0, by simp [P2]⟩ ≤ 2 * M := by
      exact upperTag_sub_lowerTag_le_two_mul (P := P2) (i := ⟨0, by simp [P2]⟩) hmin_cb hmax_cb
    have hP : P2.n = 2 := rfl
    have hgap := upperDarbouxSum_sub_lowerDarbouxSum_le_of_tags_eq_off
      P2 (⟨0, by simp [P2]⟩ : Fin P2.n) (by
        intro j hj
        have hjne : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
        have hjlt := j.isLt
        have hj' : j = (⟨1, by simp [P2]⟩ : Fin P2.n) := by
          apply Fin.ext
          change (j : ℕ) = 1
          omega
        rw [hj', htag_right.1, htag_right.2]) htag0
    simpa only [hdelta2] using hgap
  obtain ⟨P, hgapP⟩ :=
    upper_lower_gap_append_gap (P1 := P1) (P2 := P2) (M := M) (δ := δ) hgap1 hgap2
  have hgap' : upperDarbouxSum h P - lowerDarbouxSum h P < ε := by
    have hscaled := (le_div_iff₀ (show 0 < 8 * M by linarith)).mp hδ_eps
    nlinarith only [hscaled, hgapP, hε]
  exact ⟨P, hgap'⟩

/-- A function bounded in absolute value by `M` and vanishing on `[a, b]` except
at a point of that interval admits arbitrarily small Darboux sum gaps. -/
private lemma upper_lower_gap_of_eq_zero_off_singleton {a b : ℝ} {h : ℝ → ℝ} {c : ℝ} {M : ℝ}
    (hc : c ∈ Set.Icc a b) (hz : ∀ x ∈ Set.Icc a b \ {c}, h x = 0)
    (hM : ∀ x ∈ Set.Icc a b, |h x| ≤ M) (hhc : h c ≠ 0) :
    ∀ ε > 0, ∃ P : IntervalPartition a b,
      upperDarbouxSum h P - lowerDarbouxSum h P < ε := by
  classical
  have hab : a ≤ b := le_trans hc.1 hc.2
  intro ε hε
  by_cases hca : c = a
  · by_cases hlt : a < b
    · exact upper_lower_gap_left_endpoint (a := a) (b := b) (c := c) (h := h) (M := M)
        hc hz hM hhc hca hlt ε hε
    · have hEq : a = b := le_antisymm hab (not_lt.mp hlt)
      subst hEq
      exact upper_lower_gap_degenerate_interval (a := a) (h := h) ε hε
  · by_cases hcb : c = b
    · by_cases hlt : a < b
      · exact upper_lower_gap_right_endpoint (a := a) (b := b) (c := c) (h := h) (M := M)
          hc hz hM hhc hcb hlt ε hε
      · have hEq : a = b := le_antisymm hab (not_lt.mp hlt)
        subst hEq
        exact upper_lower_gap_degenerate_interval (a := a) (h := h) ε hε
    · have hca' : a < c := lt_of_le_of_ne hc.1 (by exact fun a_1 ↦ hca (id (Eq.symm a_1)))
      have hcb' : c < b := lt_of_le_of_ne hc.2 hcb
      exact upper_lower_gap_middle (a := a) (b := b) (c := c) (h := h) (M := M)
        hz hM hhc hca' hcb' ε hε

/-- For a bounded function vanishing on `[a, b]` off `c`, every lower Darboux sum
is at most zero and every upper Darboux sum is at least zero. -/
private lemma lower_upper_sum_sign_of_eq_zero_off_singleton {a b : ℝ} {h : ℝ → ℝ} {c : ℝ} {M : ℝ}
    (hM : ∀ x ∈ Set.Icc a b, |h x| ≤ M)
    (hz : ∀ x ∈ Set.Icc a b \ {c}, h x = 0) :
    ∀ P : IntervalPartition a b, lowerDarbouxSum h P ≤ 0 ∧ 0 ≤ upperDarbouxSum h P := by
  classical
  have hmin : ∀ x ∈ Set.Icc a b, -M ≤ h x := by
    intro x hx
    exact (abs_le.mp (hM x hx)).1
  have hmax : ∀ x ∈ Set.Icc a b, h x ≤ M := by
    intro x hx
    exact (abs_le.mp (hM x hx)).2
  intro P
  have hsub : ∀ i : Fin P.n,
      (0 : ℝ) ∈ h '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ) := by
    intro i
    let left := P.points (Fin.castSucc i)
    let right := P.points i.succ
    have hlt : left < right := P.mono (Fin.castSucc_lt_succ (i := i))
    by_cases hleft : left = c
    · have hright_ne : right ≠ c := by
        exact ne_of_gt (by simpa [hleft] using hlt)
      have hx : right ∈ Set.Icc left right := ⟨le_of_lt hlt, le_rfl⟩
      have hright_mem : right ∈ Set.Icc a b := P.subinterval_subset i hx
      have hx' : right ∈ Set.Icc a b \ {c} := by
        refine ⟨hright_mem, ?_⟩
        simpa [Set.mem_singleton_iff] using hright_ne
      have hright0 : h right = 0 := hz right hx'
      exact ⟨right, hx, by simp [hright0]⟩
    · have hx : left ∈ Set.Icc left right := ⟨le_rfl, le_of_lt hlt⟩
      have hleft_mem : left ∈ Set.Icc a b := P.subinterval_subset i hx
      have hx' : left ∈ Set.Icc a b \ {c} := by
        refine ⟨hleft_mem, ?_⟩
        simpa [Set.mem_singleton_iff] using hleft
      have hleft0 : h left = 0 := hz left hx'
      exact ⟨left, hx, by simp [hleft0]⟩
  have hle_term :
      ∀ i : Fin P.n, lowerTag h P i * P.delta i ≤ 0 := by
    intro i
    have hBddBelow :
        BddBelow (h '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)) := by
      refine ⟨-M, ?_⟩
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact hmin x (P.subinterval_subset i hx)
    have hle_tag :
        lowerTag h P i ≤ 0 := by
      exact csInf_le hBddBelow (hsub i)
    have hdelta_nonneg : 0 ≤ P.delta i := by
      exact le_of_lt (sub_pos.mpr (P.mono (Fin.castSucc_lt_succ (i := i))))
    exact mul_nonpos_of_nonpos_of_nonneg hle_tag hdelta_nonneg
  have hge_term :
      ∀ i : Fin P.n, 0 ≤ upperTag h P i * P.delta i := by
    intro i
    have hBddAbove :
        BddAbove (h '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)) := by
      refine ⟨M, ?_⟩
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact hmax x (P.subinterval_subset i hx)
    have hge_tag :
        0 ≤ upperTag h P i := by
      exact le_csSup hBddAbove (hsub i)
    have hdelta_nonneg : 0 ≤ P.delta i := by
      exact le_of_lt (sub_pos.mpr (P.mono (Fin.castSucc_lt_succ (i := i))))
    exact mul_nonneg hge_tag hdelta_nonneg
  have hsum_le :
      lowerDarbouxSum h P ≤ 0 := by
    have hsum_le' :
        (∑ i : Fin P.n, lowerTag h P i * P.delta i) ≤
          ∑ i : Fin P.n, (0 : ℝ) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      exact hle_term i
    simpa [lowerDarbouxSum] using hsum_le'
  have hsum_ge :
      0 ≤ upperDarbouxSum h P := by
    have hsum_ge' :
        (∑ i : Fin P.n, (0 : ℝ)) ≤
          ∑ i : Fin P.n, upperTag h P i * P.delta i := by
      refine Finset.sum_le_sum ?_
      intro i hi
      exact hge_term i
    simpa [upperDarbouxSum] using hsum_ge'
  exact ⟨hsum_le, hsum_ge⟩

/-- A function that vanishes on `[a, b]` except at a point `c ∈ Set.Icc a b`
is Riemann integrable on `[a, b]` with integral zero. -/
lemma riemannIntegral_eq_zero_of_vanishes_off_singleton {a b : ℝ} {h : ℝ → ℝ} {c : ℝ}
    (hc : c ∈ Set.Icc a b) (hz : ∀ x ∈ Set.Icc a b \ {c}, h x = 0) :
    ∃ hh : RiemannIntegrableOn h a b, riemannIntegral h a b hh = 0 := by
  classical
  have hab : a ≤ b := le_trans hc.1 hc.2
  have hbound : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |h x| ≤ M := by
    refine ⟨|h c|, ?_⟩
    intro x hx
    by_cases hxc : x = c
    · simp [hxc]
    · have hx' : x ∈ Set.Icc a b \ {c} := by
        refine ⟨hx, ?_⟩
        simpa [Set.mem_singleton_iff] using hxc
      have hx0 : h x = 0 := hz x hx'
      simp [hx0]
  by_cases hhc : h c = 0
  · have hzero : ∀ x ∈ Set.Icc a b, h x = 0 := by
      intro x hx
      by_cases hxc : x = c
      · simp [hxc, hhc]
      · have hx' : x ∈ Set.Icc a b \ {c} := by
          refine ⟨hx, ?_⟩
          simpa [Set.mem_singleton_iff] using hxc
        exact hz x hx'
    exact riemannIntegral_eq_zero_of_zero_on_Icc hab hzero
  · obtain ⟨M, hM⟩ := hbound
    have hgap :=
      upper_lower_gap_of_eq_zero_off_singleton (a := a) (b := b) (c := c) (h := h) (M := M)
        hc hz hM hhc
    have hh : RiemannIntegrableOn h a b :=
      riemannIntegrable_of_upper_lower_gap (f := h) (a := a) (b := b) ⟨M, hM⟩ hgap
    have hsum_sign :=
      lower_upper_sum_sign_of_eq_zero_off_singleton (a := a) (b := b) (c := c) (h := h) (M := M)
        hM hz
    have hnonempty_lower :
        (Set.range (fun P : IntervalPartition a b => lowerDarbouxSum h P)).Nonempty := by
      obtain ⟨P0⟩ := intervalPartition_nonempty (a := a) (b := b) hab
      refine ⟨lowerDarbouxSum h P0, ?_⟩
      exact ⟨P0, rfl⟩
    have hnonempty_upper :
        (Set.range (fun P : IntervalPartition a b => upperDarbouxSum h P)).Nonempty := by
      obtain ⟨P0⟩ := intervalPartition_nonempty (a := a) (b := b) hab
      refine ⟨upperDarbouxSum h P0, ?_⟩
      exact ⟨P0, rfl⟩
    have hlower_le : lowerDarbouxIntegral h a b ≤ 0 := by
      have hle : ∀ y ∈ Set.range (fun P : IntervalPartition a b => lowerDarbouxSum h P), y ≤ 0 := by
        intro y hy
        rcases hy with ⟨P, rfl⟩
        exact (hsum_sign P).1
      have hsup :
          sSup (Set.range (fun P : IntervalPartition a b => lowerDarbouxSum h P)) ≤ 0 :=
        csSup_le hnonempty_lower hle
      simpa [lowerDarbouxIntegral] using hsup
    have hupper_ge : 0 ≤ upperDarbouxIntegral h a b := by
      have hge : ∀ y ∈ Set.range (fun P : IntervalPartition a b => upperDarbouxSum h P), 0 ≤ y := by
        intro y hy
        rcases hy with ⟨P, rfl⟩
        exact (hsum_sign P).2
      have hinf :
          0 ≤ sInf (Set.range (fun P : IntervalPartition a b => upperDarbouxSum h P)) :=
        le_csInf hnonempty_upper hge
      simpa [upperDarbouxIntegral] using hinf
    have hEq : lowerDarbouxIntegral h a b = upperDarbouxIntegral h a b := hh.2
    have h0 : lowerDarbouxIntegral h a b = 0 := by
      linarith [hlower_le, hupper_ge, hEq]
    refine ⟨hh, ?_⟩
    simp [riemannIntegral, h0]

/-- If `f` is Riemann integrable on `[a, b]` and `g` agrees with `f` there
except at a point `c ∈ Set.Icc a b`, then `g` is Riemann integrable with the same
integral. -/
lemma riemannIntegral_congr_off_singleton {a b : ℝ} {f g : ℝ → ℝ} {c : ℝ}
    (hc : c ∈ Set.Icc a b) (hf : RiemannIntegrableOn f a b)
    (hfg : ∀ x ∈ Set.Icc a b \ {c}, g x = f x) :
    ∃ hg : RiemannIntegrableOn g a b,
      riemannIntegral g a b hg = riemannIntegral f a b hf := by
  classical
  let h : ℝ → ℝ := fun x => if x = c then g x - f x else 0
  have hz : ∀ x ∈ Set.Icc a b \ {c}, h x = 0 := by
    intro x hx
    have hxc : x ≠ c := by
      simpa [Set.mem_singleton_iff] using hx.2
    simp [h, hxc]
  have hfg' : ∀ x ∈ Set.Icc a b, g x = f x + h x := by
    intro x hx
    by_cases hxc : x = c
    · simp [h, hxc]
    · have hx' : x ∈ Set.Icc a b \ {c} := by
        refine ⟨hx, ?_⟩
        simpa [Set.mem_singleton_iff] using hxc
      have hxfg : g x = f x := hfg x hx'
      simp [h, hxc, hxfg]
  obtain ⟨hh, hEq0⟩ :=
    riemannIntegral_eq_zero_of_vanishes_off_singleton (a := a) (b := b) (c := c) hc hz
  obtain ⟨hfg_int, hsum_eq⟩ :=
    (riemannIntegral_linearity (a := a) (b := b) (α := (1 : ℝ)) (f := f) (g := h) hf hh).2
  obtain ⟨hg, hEqg⟩ := riemannIntegral_congr_on_Icc hfg' hfg_int
  refine ⟨hg, ?_⟩
  calc
    riemannIntegral g a b hg = riemannIntegral (fun x => f x + h x) a b hfg_int := hEqg
    _ = riemannIntegral f a b hf + riemannIntegral h a b hh := hsum_eq
    _ = riemannIntegral f a b hf := by simp [hEq0]

/-- If `f : [a, b] → ℝ` is Riemann integrable and `g` agrees
with `f` on `[a, b]` except on a finite set `S`, then `g` is Riemann integrable
and the integrals of `f` and `g` over `[a, b]` coincide. -/
theorem riemannIntegral_congr_off_finite {a b : ℝ} {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : RiemannIntegrableOn f a b) (hfin : S.Finite)
    (hfg : ∀ x ∈ Set.Icc a b \ S, g x = f x) :
    ∃ hg : RiemannIntegrableOn g a b,
      riemannIntegral g a b hg = riemannIntegral f a b hf := by
  classical
  let S' : Set ℝ := S ∩ Set.Icc a b
  have hfin' : S'.Finite := by
    refine hfin.subset ?_
    intro x hx
    have hx' : x ∈ S ∩ Set.Icc a b := by
      simpa [S'] using hx
    exact hx'.1
  have hfg' : ∀ x ∈ Set.Icc a b \ S', g x = f x := by
    intro x hx
    have hxS : x ∉ S := by
      intro hxS
      apply hx.2
      have hx' : x ∈ S ∩ Set.Icc a b := ⟨hxS, hx.1⟩
      simpa [S'] using hx'
    exact hfg x ⟨hx.1, hxS⟩
  have hsubset : S' ⊆ Set.Icc a b := by
    intro x hx
    have hx' : x ∈ S ∩ Set.Icc a b := by
      simpa [S'] using hx
    exact hx'.2
  have main :
      ∀ {T : Set ℝ}, T.Finite →
        (∀ {g : ℝ → ℝ}, T ⊆ Set.Icc a b →
          (∀ x ∈ Set.Icc a b \ T, g x = f x) →
          ∃ hg : RiemannIntegrableOn g a b,
            riemannIntegral g a b hg = riemannIntegral f a b hf) := by
    intro T hT
    classical
    refine Set.Finite.induction_on (s := T) (hs := hT)
      (motive := fun T : Set ℝ => fun _ =>
        ∀ {g : ℝ → ℝ}, T ⊆ Set.Icc a b →
          (∀ x ∈ Set.Icc a b \ T, g x = f x) →
          ∃ hg : RiemannIntegrableOn g a b,
            riemannIntegral g a b hg = riemannIntegral f a b hf) ?_ ?_
    · intro g hTsub hfgT
      have hfgIcc : ∀ x ∈ Set.Icc a b, g x = f x := by
        intro x hx
        have hx' : x ∈ Set.Icc a b \ (∅ : Set ℝ) := by
          exact ⟨hx, by simp⟩
        exact hfgT x hx'
      exact riemannIntegral_congr_on_Icc hfgIcc hf
    · intro c T hc hTfin hIH g hTsub hfgT
      have hcIcc : c ∈ Set.Icc a b := by
        exact hTsub (by simp)
      have hsubsetT : T ⊆ Set.Icc a b := by
        intro x hx
        exact hTsub (Set.mem_insert_of_mem c hx)
      let g' : ℝ → ℝ := fun x => if x = c then f x else g x
      have hfg' : ∀ x ∈ Set.Icc a b \ T, g' x = f x := by
        intro x hx
        by_cases hxc : x = c
        · simp [g', hxc]
        · have hx' : x ∈ Set.Icc a b \ insert c T := by
            refine ⟨hx.1, ?_⟩
            intro hxins
            rcases (by simpa [Set.mem_insert_iff] using hxins) with hxc' | hxT
            · exact hxc hxc'
            · exact hx.2 hxT
          have hxfg : g x = f x := hfgT x hx'
          simp [g', hxc, hxfg]
      obtain ⟨hg', hEq'⟩ := hIH (g := g') hsubsetT hfg'
      have hgg' : ∀ x ∈ Set.Icc a b \ ({c} : Set ℝ), g x = g' x := by
        intro x hx
        have hxc : x ≠ c := by
          simpa using hx.2
        simp [g', hxc]
      obtain ⟨hg, hEqg⟩ :=
        riemannIntegral_congr_off_singleton (a := a) (b := b)
          (f := g') (g := g) (c := c) hcIcc hg' hgg'
      refine ⟨hg, ?_⟩
      calc
        riemannIntegral g a b hg = riemannIntegral g' a b hg' := hEqg
        _ = riemannIntegral f a b hf := hEq'
  have hmain := main (T := S') hfin' (g := g) hsubset hfg'
  exact hmain

/-- A real-valued function that is nondecreasing on the closed interval `[a, b]`
is Riemann integrable there. -/
lemma MonotoneOn.riemannIntegrableOn {a b : ℝ} {f : ℝ → ℝ}
    (hmono : MonotoneOn f (Set.Icc a b)) :
    RiemannIntegrableOn f a b := by
  classical
  by_cases hab : a ≤ b
  · set M : ℝ := max (|f a|) (|f b|) with hM
    have hbound : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M := by
      refine ⟨M, ?_⟩
      intro x hx
      have hax : f a ≤ f x := hmono ⟨le_rfl, hab⟩ hx hx.1
      have hxb : f x ≤ f b := hmono hx ⟨hab, le_rfl⟩ hx.2
      have hfa : |f a| ≤ M := by
        simp [hM]
      have hfb : |f b| ≤ M := by
        simp [hM]
      have hfa' : -M ≤ f a ∧ f a ≤ M := abs_le.mp hfa
      have hfb' : -M ≤ f b ∧ f b ≤ M := abs_le.mp hfb
      have hlow : -M ≤ f x := le_trans hfa'.1 hax
      have hhigh : f x ≤ M := le_trans hxb hfb'.2
      exact abs_le.mpr ⟨hlow, hhigh⟩
    have hgap :
        ∀ ε > 0, ∃ P : IntervalPartition a b,
          upperDarbouxSum f P - lowerDarbouxSum f P < ε := by
      intro ε hε
      by_cases hlt : a < b
      · have hfa_le_fb : f a ≤ f b := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
        set D : ℝ := f b - f a
        have hD_nonneg : 0 ≤ D := by
          dsimp [D]
          linarith [hfa_le_fb]
        have hDpos : 0 < D + 1 := by
          linarith [hD_nonneg]
        set δ : ℝ := ε / (D + 1) with hδ
        have hδpos : 0 < δ := by
          exact div_pos hε hDpos
        obtain ⟨P, hdelta⟩ := intervalPartition_small_delta (a := a) (b := b) hlt hδpos
        have htag_gap (i : Fin P.n) :
            upperTag f P i - lowerTag f P i ≤
              f (P.points i.succ) - f (P.points (Fin.castSucc i)) := by
          have hle : P.points (Fin.castSucc i) ≤ P.points i.succ :=
            le_of_lt (P.mono (Fin.castSucc_lt_succ (i := i)))
          have hnonempty :
              (f '' Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ)).Nonempty := by
            refine ⟨f (P.points (Fin.castSucc i)), ?_⟩
            exact ⟨P.points (Fin.castSucc i), ⟨le_rfl, hle⟩, rfl⟩
          have hlow :
              f (P.points (Fin.castSucc i)) ≤ lowerTag f P i := by
            refine le_csInf hnonempty ?_
            intro y hy
            rcases hy with ⟨x, hx, rfl⟩
            have hxIcc : x ∈ Set.Icc a b := P.subinterval_subset i hx
            have hleftIcc : P.points (Fin.castSucc i) ∈ Set.Icc a b :=
              P.subinterval_subset i ⟨le_rfl, hle⟩
            exact hmono hleftIcc hxIcc hx.1
          have hupp :
              upperTag f P i ≤ f (P.points i.succ) := by
            refine csSup_le hnonempty ?_
            intro y hy
            rcases hy with ⟨x, hx, rfl⟩
            have hxIcc : x ∈ Set.Icc a b := P.subinterval_subset i hx
            have hrightIcc : P.points i.succ ∈ Set.Icc a b :=
              P.subinterval_subset i ⟨hle, le_rfl⟩
            exact hmono hxIcc hrightIcc hx.2
          linarith
        have hdelta_nonneg (i : Fin P.n) : 0 ≤ P.delta i := by
          exact le_of_lt (sub_pos.mpr (P.mono (Fin.castSucc_lt_succ (i := i))))
        have hdiff_nonneg (i : Fin P.n) :
            0 ≤ f (P.points i.succ) - f (P.points (Fin.castSucc i)) := by
          have hle : P.points (Fin.castSucc i) ≤ P.points i.succ :=
            le_of_lt (P.mono (Fin.castSucc_lt_succ (i := i)))
          have hleftIcc : P.points (Fin.castSucc i) ∈ Set.Icc a b :=
            P.subinterval_subset i ⟨le_rfl, hle⟩
          have hrightIcc : P.points i.succ ∈ Set.Icc a b :=
            P.subinterval_subset i ⟨hle, le_rfl⟩
          have hle' : f (P.points (Fin.castSucc i)) ≤ f (P.points i.succ) :=
            hmono hleftIcc hrightIcc hle
          linarith
        have hgap_le : upperDarbouxSum f P - lowerDarbouxSum f P ≤ δ * D := by
          have sum_succ_sub_castSucc : ∀ {n : ℕ} (g : Fin (n + 1) → ℝ),
              (∑ i : Fin n, (g i.succ - g (Fin.castSucc i))) =
                g (Fin.last n) - g 0 := by
            intro n g
            induction n with
            | zero =>
                simp
            | succ n ih =>
                have hsum :=
                  (Fin.sum_univ_succ (f := fun i : Fin (n + 1) =>
                    (g i.succ - g (Fin.castSucc i))))
                have hih :
                    (∑ i : Fin n,
                        (g (i.succ).succ - g (Fin.castSucc (i.succ)))) =
                      g (Fin.last (n + 1)) - g 1 := by
                  simpa using (ih (g := fun j : Fin (n + 1) => g j.succ))
                calc
                  (∑ i : Fin (n + 1), (g i.succ - g (Fin.castSucc i)))
                      = (g (Fin.succ 0) - g (Fin.castSucc 0)) +
                          ∑ i : Fin n,
                            (g (i.succ).succ - g (Fin.castSucc (i.succ))) := hsum
                  _ = (g (Fin.succ 0) - g (Fin.castSucc 0)) +
                      (g (Fin.last (n + 1)) - g 1) := by
                        rw [hih]
                  _ = (g 1 - g 0) + (g (Fin.last (n + 1)) - g 1) := by
                        simp
                  _ = g (Fin.last (n + 1)) - g 0 := by ring
          have hsum_le :
              ∑ i : Fin P.n, (upperTag f P i - lowerTag f P i) * P.delta i ≤
                ∑ i : Fin P.n,
                  (f (P.points i.succ) - f (P.points (Fin.castSucc i))) * P.delta i := by
            refine Finset.sum_le_sum ?_
            intro i hi
            exact mul_le_mul_of_nonneg_right (htag_gap i) (hdelta_nonneg i)
          have hsum_le' :
              ∑ i : Fin P.n,
                  (f (P.points i.succ) - f (P.points (Fin.castSucc i))) * P.delta i ≤
                ∑ i : Fin P.n,
                  (f (P.points i.succ) - f (P.points (Fin.castSucc i))) * δ := by
            refine Finset.sum_le_sum ?_
            intro i hi
            have hle : P.delta i ≤ δ := le_of_lt (hdelta i)
            exact mul_le_mul_of_nonneg_left hle (hdiff_nonneg i)
          have hmul_sum :
              ∑ i : Fin P.n,
                  (f (P.points i.succ) - f (P.points (Fin.castSucc i))) * δ =
                δ * ∑ i : Fin P.n,
                  (f (P.points i.succ) - f (P.points (Fin.castSucc i))) := by
            simpa [mul_comm, mul_left_comm, mul_assoc] using
              (Finset.mul_sum (s := (Finset.univ : Finset (Fin P.n)))
                (f := fun i : Fin P.n =>
                  f (P.points i.succ) - f (P.points (Fin.castSucc i))) δ).symm
          have hsum_diff :
              ∑ i : Fin P.n,
                  (f (P.points i.succ) - f (P.points (Fin.castSucc i))) =
                f b - f a := by
            have h := sum_succ_sub_castSucc (g := fun j : Fin (P.n + 1) => f (P.points j))
            simpa [P.left_eq, P.right_eq, Fin.last] using h
          calc
            upperDarbouxSum f P - lowerDarbouxSum f P
                = ∑ i : Fin P.n, (upperTag f P i - lowerTag f P i) * P.delta i :=
                  upperDarbouxSum_sub_lowerDarbouxSum f P
            _ ≤ ∑ i : Fin P.n,
                  (f (P.points i.succ) - f (P.points (Fin.castSucc i))) * P.delta i := hsum_le
            _ ≤ ∑ i : Fin P.n,
                  (f (P.points i.succ) - f (P.points (Fin.castSucc i))) * δ := hsum_le'
            _ = δ * ∑ i : Fin P.n,
                  (f (P.points i.succ) - f (P.points (Fin.castSucc i))) := hmul_sum
            _ = δ * (f b - f a) := by
                  simp [hsum_diff]
            _ = δ * D := by
                  simp [D]
        have hfrac : D / (D + 1) < 1 := by
          have hDlt : D < D + 1 := by linarith
          exact (div_lt_one hDpos).2 hDlt
        have hmul : ε * (D / (D + 1)) < ε := by
          simpa using (mul_lt_mul_of_pos_left hfrac hε)
        have hδ_mul : δ * D = ε * (D / (D + 1)) := by
          simp [hδ, div_eq_mul_inv, mul_comm, mul_left_comm]
        have hgap_lt : upperDarbouxSum f P - lowerDarbouxSum f P < ε := by
          have hδ_mul_lt : δ * D < ε := by
            simpa [hδ_mul] using hmul
          exact lt_of_le_of_lt hgap_le hδ_mul_lt
        exact ⟨P, hgap_lt⟩
      · have hEq : a = b := le_antisymm hab (not_lt.mp hlt)
        subst hEq
        exact upper_lower_gap_degenerate_interval (a := a) (h := f) ε hε
    exact riemannIntegrable_of_upper_lower_gap hbound hgap
  · exact riemannIntegrableOn_of_lt (lt_of_not_ge hab)
