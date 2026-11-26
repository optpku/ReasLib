module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.EReal.Operations

@[expose] public section

open scoped BigOperators

universe u v

noncomputable section

/-- Coercing a finite real sum to the extended reals equals the sum of the coerced terms. -/
lemma ereal_coe_sum {κ : Type*} (s : Finset κ) (φ : κ → ℝ) :
    (((∑ i ∈ s, φ i : ℝ) : EReal)) = ∑ i ∈ s, ((φ i : ℝ) : EReal) := by
  classical
  -- Induct over the finite set and push the coercion through one inserted term at a time.
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha hs
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, hs]

/-- A finite sum of extended-real terms is never `⊥` when no summand is
`⊥`. -/
lemma EReal.finset_sum_ne_bot {κ : Type*} (s : Finset κ) (φ : κ → EReal)
    (hφ : ∀ i ∈ s, φ i ≠ ⊥) :
    Finset.sum s φ ≠ ⊥ := by
  classical
  revert hφ
  refine Finset.induction_on s ?_ ?_
  · intro hφ
    simp
  · intro a s ha hs hφ
    rw [Finset.sum_insert ha, EReal.add_ne_bot_iff]
    refine ⟨hφ a (by simp), hs ?_⟩
    intro i hi
    exact hφ i (by simp [hi])

/-- A sum over a finite type of values in `]-∞,+∞]` still lies in `]-∞,+∞]`. -/
theorem EReal.fintype_sum_mem_Ioi_bot {I : Type*} [Fintype I]
    (a : I → Set.Ioi (⊥ : EReal)) : (∑ i, (a i : EReal)) ∈ Set.Ioi (⊥ : EReal) :=
  bot_lt_iff_ne_bot.mpr <|
    EReal.finset_sum_ne_bot Finset.univ (fun i ↦ (a i : EReal)) (fun i _ ↦ (a i).2.ne')

/-- An extended-real finite sum whose summands avoid both infinities equals the coercion
of the sum of their real values. -/
lemma EReal.finset_sum_eq_coe_sum_toReal {κ : Type*} (s : Finset κ) (φ : κ → EReal)
    (h_top : ∀ i ∈ s, φ i ≠ ⊤) (h_bot : ∀ i ∈ s, φ i ≠ ⊥) :
    s.sum φ = ((s.sum (fun i ↦ (φ i).toReal) : ℝ) : EReal) := by
  rw [ereal_coe_sum]
  exact Finset.sum_congr rfl (fun i hi ↦ (EReal.coe_toReal (h_top i hi) (h_bot i hi)).symm)

/-- A finite sum of extended-real values is strictly below top whenever every summand is strictly below top. -/
lemma ereal_sum_lt_top {κ : Type*} (s : Finset κ) (φ : κ → EReal)
    (hφ : ∀ i ∈ s, φ i < ⊤) :
    (∑ i ∈ s, φ i) < ⊤ := by
  classical
  revert hφ
  refine Finset.induction_on s ?_ ?_
  · intro hφ
    simp
  · intro a s ha hs hφ
    have ha_top : φ a < ⊤ := hφ a (by simp)
    have hs_top : (∑ i ∈ s, φ i) < ⊤ := hs (fun i hi ↦ hφ i (by simp [hi]))
    -- Adding one more finite head term keeps the finite sum finite.
    rw [Finset.sum_insert ha]
    exact EReal.add_lt_top (lt_top_iff_ne_top.mp ha_top) (lt_top_iff_ne_top.mp hs_top)

/-- A nonnegative finite `EReal` scalar distributes across a finite
sum. -/
lemma EReal.mul_finset_sum_of_nonneg_of_ne_top {I : Type v}
    (a : EReal) (ha_nonneg : 0 ≤ a) (ha_ne_top : a ≠ ⊤) (s : Finset I) (b : I → EReal) :
    a * s.sum b = s.sum (fun i ↦ a * b i) := by
  classical
  -- This is the finite-sum induction form of `EReal.left_distrib_of_nonneg_of_ne_top`.
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro i s his ih
    rw [Finset.sum_insert his, Finset.sum_insert his,
      EReal.left_distrib_of_nonneg_of_ne_top ha_nonneg ha_ne_top, ih]

/-- A finite sum of real-coe values in `EReal` is the coe of the real sum. -/
lemma ereal_sum_coe {ι : Type*} (s : Finset ι) (r : ι → Real) :
    s.sum (fun i => ((r i : Real) : EReal)) = ((s.sum r : Real) : EReal) := by
  exact (ereal_coe_sum s r).symm
