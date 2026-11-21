module

public import ReasLib.Analysis.Convex.NegativeLog
public import ReasLib.Analysis.InnerProductSpace.StrongDual
public import ReasLib.LinearAlgebra.Matrix.Dual
public import ReasLib.Analysis.Order.PositiveOrthant
public import ReasLib.Analysis.Real.ExtendedSupInf

@[expose] public section

open Matrix
open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-- The coordinatewise negative-log barrier on `Fin n → ℝ`, equal to the sum of the scalar
negative-log barriers over the coordinates. -/
def sum_negative_log_barrier (n : ℕ) : (Fin n → ℝ) → EReal :=
  fun x ↦ ∑ i, negative_log_barrier (x i)

/-- The finite sum of scalar negative-log barriers equals minus the sum of the logarithms
on the strictly positive orthant and equals `∞` elsewhere. -/
theorem sum_negative_log_barrier_apply (x : Fin n → ℝ) :
    sum_negative_log_barrier n x =
      if ∀ i : Fin n, 0 < x i then ((-∑ i : Fin n, Real.log (x i) : ℝ) : EReal) else ⊤ := by
  classical
  by_cases hx : ∀ i : Fin n, 0 < x i
  · -- On the positive orthant, every summand is the finite value `-log (x i)`.
    rw [if_pos hx]
    calc
      sum_negative_log_barrier n x
          = ∑ i : Fin n, ((-Real.log (x i) : ℝ) : EReal) := by
              simp [sum_negative_log_barrier, negative_log_barrier, hx]
      _ = (((∑ i : Fin n, -Real.log (x i) : ℝ)) : EReal) := by
            symm
            simpa using (ereal_coe_finset_sum Finset.univ (fun i : Fin n ↦ -Real.log (x i)))
      _ = ((-∑ i : Fin n, Real.log (x i) : ℝ) : EReal) := by
            congr 1
            simp [Finset.sum_neg_distrib]
  · -- If one coordinate is nonpositive, its scalar barrier is `⊤`, so the whole sum is `⊤`.
    rw [if_neg hx]
    obtain ⟨i, hi⟩ := not_forall.mp hx
    have hrest_ne_bot :
        Finset.sum (Finset.univ.erase i) (fun j : Fin n ↦ negative_log_barrier (x j)) ≠ ⊥ := by
      -- Every remaining scalar barrier stays away from `⊥`.
      exact finset_sum_ne_bot_of_forall_neBot
        (fun (j : Fin n) (z : Fin n → ℝ) ↦ negative_log_barrier (z j))
        (Finset.univ.erase i) (fun j hj z ↦ by
          by_cases hj' : 0 < z j
          · simp [negative_log_barrier, hj']
          · simp [negative_log_barrier, hj']) x
    calc
      sum_negative_log_barrier n x
          = negative_log_barrier (x i) +
              Finset.sum (Finset.univ.erase i) (fun j : Fin n ↦ negative_log_barrier (x j)) := by
                rw [sum_negative_log_barrier]
                symm
                exact Finset.add_sum_erase Finset.univ
                  (fun j : Fin n ↦ negative_log_barrier (x j)) (Finset.mem_univ i)
      _ = ⊤ := by
            rw [show negative_log_barrier (x i) = ⊤ by simp [negative_log_barrier, hi]]
            exact EReal.top_add_of_ne_bot hrest_ne_bot

/-- On the positive orthant `positiveOrthant n`, the finite separable negative-log barrier is the
finite sum `-∑ i, log (x i)`. -/
@[simp] theorem sum_negative_log_barrier_of_mem_positiveOrthant
    {x : Fin n → ℝ} (hx : x ∈ positiveOrthant n) :
    sum_negative_log_barrier n x = ((-∑ i : Fin n, Real.log (x i) : ℝ) : EReal) := by
  have hx' : ∀ i : Fin n, 0 < x i := (mem_positiveOrthant_iff n).mp hx
  rw [sum_negative_log_barrier_apply]
  simp [hx']

/-- Outside the positive orthant `positiveOrthant n`, the finite separable negative-log barrier is
`∞`. -/
@[simp] theorem sum_negative_log_barrier_of_not_mem_positiveOrthant
    {x : Fin n → ℝ} (hx : x ∉ positiveOrthant n) :
    sum_negative_log_barrier n x = (⊤ : EReal) := by
  have hx' : ¬ ∀ i : Fin n, 0 < x i :=
    fun h ↦ hx ((mem_positiveOrthant_iff n).mpr h)
  rw [sum_negative_log_barrier_apply]
  simp [hx']

/-- The sum of the scalar negative-log conjugate values equals minus the dimension minus
the sum of logarithms of the negated coordinates on the negative orthant, and `∞` elsewhere. -/
lemma sum_negative_log_barrier_scalar_conjugates (y : Fin n → ℝ) :
    (∑ i : Fin n, if y i < 0 then ((-1 - Real.log (-y i) : ℝ) : EReal) else ⊤) =
      if ∀ i : Fin n, y i < 0 then
        ((-(n : ℝ) - ∑ i : Fin n, Real.log (-y i) : ℝ) : EReal)
      else ⊤ := by
  classical
  by_cases hy : ∀ i : Fin n, y i < 0
  · -- If every coordinate is negative, the scalar finite values sum inside `EReal`.
    rw [if_pos hy]
    have hconst : (∑ _i : Fin n, (-1 : ℝ)) = -(n : ℝ) := by
      calc
        (∑ _i : Fin n, (-1 : ℝ)) = (Fintype.card (Fin n) : ℕ) • (-1 : ℝ) := by simp
        _ = -((Fintype.card (Fin n) : ℕ) : ℝ) := by
              rw [nsmul_eq_mul]
              ring
        _ = -(n : ℝ) := by simp
    have hreal :
        (∑ i : Fin n, (-1 - Real.log (-y i) : ℝ)) =
          (-(n : ℝ) - ∑ i : Fin n, Real.log (-y i) : ℝ) := by
      -- Separate the constant `-1` contribution from the logarithmic sum.
      rw [Finset.sum_sub_distrib, hconst]
    calc
      (∑ i : Fin n, if y i < 0 then ((-1 - Real.log (-y i) : ℝ) : EReal) else ⊤)
          = ∑ i : Fin n, ((-1 - Real.log (-y i) : ℝ) : EReal) := by
              simp [hy]
      _ = (((∑ i : Fin n, (-1 - Real.log (-y i) : ℝ)) : ℝ) : EReal) := by
            symm
            simpa using
              (ereal_coe_finset_sum Finset.univ (fun i : Fin n ↦ -1 - Real.log (-y i)))
      _ = ((-(n : ℝ) - ∑ i : Fin n, Real.log (-y i) : ℝ) : EReal) := by
            rw [hreal]
  · -- If one coordinate violates negativity, the corresponding scalar conjugate is `⊤`.
    rw [if_neg hy]
    obtain ⟨i, hi⟩ := not_forall.mp hy
    have hrest_ne_bot :
        Finset.sum (Finset.univ.erase i)
            (fun j : Fin n ↦ if y j < 0 then ((-1 - Real.log (-y j) : ℝ) : EReal) else ⊤) ≠ ⊥ :=
      by
        -- Each scalar conjugate value is either a real coercion or `⊤`, so never `⊥`.
        exact finset_sum_ne_bot_of_forall_neBot
          (fun (j : Fin n) (z : Fin n → ℝ) ↦
            if z j < 0 then ((-1 - Real.log (-z j) : ℝ) : EReal) else ⊤)
          (Finset.univ.erase i) (fun j hj z ↦ by
            by_cases hj' : z j < 0
            · simpa [hj'] using (EReal.coe_ne_bot (-1 - Real.log (-z j) : ℝ))
            · simp [hj']) y
    calc
      (∑ i : Fin n, if y i < 0 then ((-1 - Real.log (-y i) : ℝ) : EReal) else ⊤)
          = (if y i < 0 then ((-1 - Real.log (-y i) : ℝ) : EReal) else ⊤) +
              Finset.sum (Finset.univ.erase i)
                (fun j : Fin n ↦ if y j < 0 then ((-1 - Real.log (-y j) : ℝ) : EReal) else ⊤) := by
                  symm
                  exact Finset.add_sum_erase Finset.univ
                    (fun j : Fin n ↦
                      if y j < 0 then ((-1 - Real.log (-y j) : ℝ) : EReal) else ⊤)
                    (Finset.mem_univ i)
      _ = ⊤ := by
            rw [show (if y i < 0 then ((-1 - Real.log (-y i) : ℝ) : EReal) else ⊤) = ⊤ by
                  simp [hi]]
            exact EReal.top_add_of_ne_bot hrest_ne_bot

/-- The algebraic-dual Fenchel conjugate of the coordinate negative-log barrier equals
`-n - ∑ i, log (-y i)` on the strictly negative orthant and equals `∞` elsewhere,
with the dual vector represented by the dot-product pairing. -/
theorem sum_negative_log_barrier_conjugate_eq
    (y : Fin n → ℝ) :
    conjugate_function (sum_negative_log_barrier n) (dotProductEquiv ℝ (Fin n) y) =
      if ∀ i : Fin n, y i < 0 then
        ((-(n : ℝ) - ∑ i : Fin n, Real.log (-y i) : ℝ) : EReal)
      else ⊤ := by
  have hseparable :
      conjugate_function (sum_negative_log_barrier n)
          (LinearMap.lsum ℝ (fun _ : Fin n ↦ ℝ) ℝ
            (fun i ↦ LinearMap.toSpanSingleton ℝ ℝ (y i))) =
        ∑ i : Fin n, conjugate_function negative_log_barrier
          (LinearMap.toSpanSingleton ℝ ℝ (y i)) := by
    -- Rewrite the barrier as a separable sum and apply conjugate decomposition.
    simpa [sum_negative_log_barrier] using!
      (conjugate_function_separable_sum_eq_sum_conjugate_function
        (f := fun _ : Fin n ↦ negative_log_barrier)
        (h_proper := fun _ ↦ isProperExtendedRealFunction_negative_log_barrier)
        (y := fun i ↦ LinearMap.toSpanSingleton ℝ ℝ (y i)))
  -- Convert the Euclidean pairing dual into the product dual.
  rw [← lsum_toSpanSingleton_eq_dotProductEquiv y, hseparable]
  calc
    (∑ i : Fin n, conjugate_function negative_log_barrier
        (LinearMap.toSpanSingleton ℝ ℝ (y i)))
        = ∑ i : Fin n, if y i < 0 then ((-1 - Real.log (-y i) : ℝ) : EReal) else ⊤ := by
            -- Apply the scalar negative-log conjugate formula.
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [toSpanSingletonReal_eq_toDualMap]
            simpa [conjugate_function_primal_apply] using negative_log_barrier_conjugate_eq (y i)
    _ = if ∀ i : Fin n, y i < 0 then
          ((-(n : ℝ) - ∑ i : Fin n, Real.log (-y i) : ℝ) : EReal)
        else ⊤ := sum_negative_log_barrier_scalar_conjugates y

end
