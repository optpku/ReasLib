module

public import Mathlib.Tactic.Cases
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Sort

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
public import Mathlib.Tactic.FieldSimp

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
