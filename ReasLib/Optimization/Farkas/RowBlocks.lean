/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Farkas.Rows

/-!
# Farkas certificates for blocks of constraints

These alternatives concern finite real linear systems with strict inequalities, weak
inequalities, or equalities. When the weak tail is feasible, infeasibility of the
system with a strict prefix is certified by nonnegative multipliers that cancel
the normals, give a nonpositive weighted bound, and give positive weight to some
strict row. Infeasibility of the weak tail alone has a certificate supported on
the tail with a strictly negative weighted bound. For a system of weak inequalities
and equalities, the multipliers on the equality rows may have either sign.
-/

open scoped BigOperators Matrix

public section

namespace Matrix

/-- A strict/weak feasible point is incompatible with a nonnegative row certificate having
a nonzero strict weight, zero weighted normal, and nonpositive weighted bound. -/
private lemma mixed_certificate_excludes_feasible
    {m n : ℕ} (a : Fin m → (Fin n → ℝ)) (α : Fin m → ℝ) (k : ℕ)
    {x : Fin n → ℝ}
    (hxStrict : ∀ i : Fin m, i.1 < k → dotProduct (a i) x < α i)
    (hxWeak : ∀ i : Fin m, k ≤ i.1 → dotProduct (a i) x ≤ α i)
    {l : Fin m → ℝ}
    (hl_nonneg : ∀ i : Fin m, 0 ≤ l i)
    (hFirstNonzero : ∃ i : Fin m, i.1 < k ∧ l i ≠ 0)
    (hsum_zero : (∑ i, l i • a i) = 0)
    (hscalar_nonpos : (∑ i, l i * α i) ≤ 0) : False := by
  -- Multiply each inequality by the matching nonnegative coefficient and sum the results.
  have hweighted_lt :
      ∑ i : Fin m, l i * dotProduct (a i) x < ∑ i : Fin m, l i * α i := by
    refine Finset.sum_lt_sum ?_ ?_
    · intro i hi
      by_cases hki : i.1 < k
      · exact mul_le_mul_of_nonneg_left (le_of_lt (hxStrict i hki)) (hl_nonneg i)
      · exact mul_le_mul_of_nonneg_left (hxWeak i (Nat.le_of_not_lt hki)) (hl_nonneg i)
    · rcases hFirstNonzero with ⟨i0, hi0lt, hi0ne⟩
      refine ⟨i0, by simp, ?_⟩
      have hi0pos : 0 < l i0 := lt_of_le_of_ne (hl_nonneg i0) (Ne.symm hi0ne)
      exact mul_lt_mul_of_pos_left (hxStrict i0 hi0lt) hi0pos
  -- The vanishing normal sum turns the weighted left side into `0`, forcing positivity of
  -- the scalar combination and contradicting the certificate hypothesis `≤ 0`.
  have hdot_sum :
      ∑ i : Fin m, l i * dotProduct (a i) x = dotProduct (∑ i : Fin m, l i • a i) x := by
    calc
      ∑ i : Fin m, l i * dotProduct (a i) x
          = ∑ i : Fin m, dotProduct (l i • a i) x := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              simp [smul_eq_mul]
      _ = dotProduct (∑ i : Fin m, l i • a i) x := by
            symm
            simpa using
              (sum_dotProduct (s := (Finset.univ : Finset (Fin m)))
                (u := fun i => l i • a i) (v := x))
  have hleft_zero : ∑ i : Fin m, l i * dotProduct (a i) x = 0 := by
    rw [hdot_sum, hsum_zero]
    simp
  have hscalar_pos : 0 < ∑ i : Fin m, l i * α i := by
    linarith
  linarith

/-- If the weak tail is feasible, exactly one of two assertions holds: the system with
strict prefix and weak tail is feasible, or nonnegative row multipliers annihilate the
normals, give a nonpositive weighted bound, and have a nonzero weight in the strict prefix. -/
theorem strictWeak_or_row_certificate
    {m n : ℕ} (a : Fin m → (Fin n → ℝ)) (α : Fin m → ℝ) (k : ℕ)
    (hk_lower : 1 ≤ k) (hk_upper : k ≤ m)
    (hconsistent :
      ∃ x : Fin n → ℝ, ∀ i : Fin m, k ≤ i.1 → dotProduct (a i) x ≤ α i) :
    ((∃ x : Fin n → ℝ,
        (∀ i : Fin m, i.1 < k → dotProduct (a i) x < α i) ∧
          ∀ i : Fin m, k ≤ i.1 → dotProduct (a i) x ≤ α i) ∨
        ∃ l : Fin m → ℝ,
          (∀ i : Fin m, 0 ≤ l i) ∧
            (∃ i : Fin m, i.1 < k ∧ l i ≠ 0) ∧
              (∑ i, l i • a i) = 0 ∧ (∑ i, l i * α i) ≤ 0) ∧
      ¬((∃ x : Fin n → ℝ,
          (∀ i : Fin m, i.1 < k → dotProduct (a i) x < α i) ∧
            ∀ i : Fin m, k ≤ i.1 → dotProduct (a i) x ≤ α i) ∧
        ∃ l : Fin m → ℝ,
          (∀ i : Fin m, 0 ≤ l i) ∧
            (∃ i : Fin m, i.1 < k ∧ l i ≠ 0) ∧
              (∑ i, l i • a i) = 0 ∧ (∑ i, l i * α i) ≤ 0) := by
  classical
  constructor
  · let e : Fin m → ℝ := fun i => if i.val < k then 1 else 0
    let A : Matrix (Fin m) (Fin n ⊕ Unit) ℝ :=
      Matrix.of fun i => Sum.elim (a i) (fun _ => e i)
    let c : (Fin n ⊕ Unit) → ℝ := Sum.elim 0 1
    have heval (x : (Fin n ⊕ Unit) → ℝ) (i : Fin m) :
        (A *ᵥ x) i = dotProduct (a i) (x ∘ Sum.inl) + e i * x (Sum.inr ()) := by
      have hx : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
        funext j
        cases j <;> rfl
      change dotProduct (Sum.elim (a i) (fun _ => e i)) x = _
      rw [← hx, sumElim_dotProduct_sumElim]
      simp
    have hobj (x : (Fin n ⊕ Unit) → ℝ) : c ⬝ᵥ x = x (Sum.inr ()) := by
      have hx : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
        funext j
        cases j <;> rfl
      calc
        c ⬝ᵥ x = c ⬝ᵥ Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := congrArg (dotProduct c) hx.symm
        _ = x (Sum.inr ()) := by simp [c, dotProduct]
    have hlift (x : Fin n → ℝ)
        (hx : ∀ i : Fin m, k ≤ i.val → dotProduct (a i) x ≤ α i) :
        ∃ y : (Fin n ⊕ Unit) → ℝ, A *ᵥ y ≤ α ∧
          ((∀ i : Fin m, i.val < k → dotProduct (a i) x < α i) → 0 < c ⬝ᵥ y) := by
      let strictRows := Finset.univ.filter (fun i : Fin m => i.val < k)
      let i₀ : Fin m := ⟨0, by omega⟩
      have hprefix : strictRows.Nonempty := ⟨i₀, by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, show 0 < k by omega⟩⟩
      obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image strictRows
        (fun j : Fin m => α j - dotProduct (a j) x) hprefix
      refine ⟨Sum.elim x (fun _ => α i - dotProduct (a i) x), ?_, ?_⟩
      · intro j
        rw [heval]
        by_cases hj : j.val < k
        · have ht := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
          change α i - dotProduct (a i) x ≤ α j - dotProduct (a j) x at ht
          simpa [e, hj, Function.comp_def] using
            (show dotProduct (a j) x + (α i - dotProduct (a i) x) ≤ α j by linarith)
        · simpa [e, hj, Function.comp_def] using hx j (Nat.le_of_not_lt hj)
      · intro hstrict
        rw [hobj]
        exact sub_pos.mpr (hstrict i (Finset.mem_filter.mp hi).2)
    have hpositive_iff :
        (∃ y : (Fin n ⊕ Unit) → ℝ, A *ᵥ y ≤ α ∧ 0 < c ⬝ᵥ y) ↔
          ∃ x : Fin n → ℝ,
            (∀ i : Fin m, i.val < k → dotProduct (a i) x < α i) ∧
              ∀ i : Fin m, k ≤ i.val → dotProduct (a i) x ≤ α i := by
      constructor
      · rintro ⟨x, hx, ht⟩
        rw [hobj] at ht
        refine ⟨x ∘ Sum.inl, ?_, ?_⟩
        · intro i hi
          have h := hx i
          rw [heval] at h
          simp [e, hi] at h
          linarith
        · intro i hi
          have h := hx i
          rw [heval] at h
          simpa [e, Nat.not_lt_of_ge hi] using h
      · rintro ⟨x, hstrict, hweak⟩
        obtain ⟨y, hy, ht⟩ := hlift x hweak
        exact ⟨y, hy, ht hstrict⟩
    by_cases hpositive : ∃ y : (Fin n ⊕ Unit) → ℝ, A *ᵥ y ≤ α ∧ 0 < c ⬝ᵥ y
    · exact Or.inl (hpositive_iff.mp hpositive)
    right
    have hP : Set.Nonempty {x : (Fin n ⊕ Unit) → ℝ | A *ᵥ x ≤ α} := by
      obtain ⟨x, hx⟩ := hconsistent
      obtain ⟨y, hy, _⟩ := hlift x hx
      exact ⟨y, hy⟩
    have hvalid : ∀ ⦃x : (Fin n ⊕ Unit) → ℝ⦄,
        x ∈ {x : (Fin n ⊕ Unit) → ℝ | A *ᵥ x ≤ α} → c ⬝ᵥ x ≤ 0 := by
      intro x hx
      exact le_of_not_gt (fun ht => hpositive ⟨x, hx, ht⟩)
    obtain ⟨l, hl, hrow, hbound⟩ :=
      (_root_.valid_iff_exists_nonneg_row_multiplier A α c 0 hP).mp hvalid
    refine ⟨l, hl, ?_, ?_, hbound⟩
    · have htotal : (∑ i, l i * e i) = 1 := by
        simpa [Matrix.vecMul, dotProduct, A, c] using congrFun hrow (Sum.inr ())
      by_contra! hzero
      have hz : (∑ i, l i * e i) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        by_cases hi : i.val < k
        · simp [hzero i hi]
        · simp [e, hi]
      linarith
    · ext j
      simpa [Matrix.vecMul, dotProduct, A, c, Finset.sum_apply] using congrFun hrow (Sum.inl j)
  · rintro ⟨⟨x, hxStrict, hxWeak⟩, l, hl, hFirst, hsum, hscalar⟩
    exact mixed_certificate_excludes_feasible a α k hxStrict hxWeak hl hFirst hsum hscalar

/-- Replacing the prefix with zero rows and zero bounds preserves weak-tail feasibility. -/
private lemma feasible_zeroed_prefix_iff
    {m n k : ℕ} (a : Fin m → (Fin n → ℝ)) (α : Fin m → ℝ) :
    (∃ x : Fin n → ℝ,
      ∀ i : Fin m, dotProduct (if i.1 < k then 0 else a i) x ≤ if i.1 < k then 0 else α i) ↔
      ∃ x : Fin n → ℝ, ∀ i : Fin m, k ≤ i.1 → dotProduct (a i) x ≤ α i := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    -- On the tail block, the dummy family agrees with the original data.
    intro i hki
    simpa [Nat.not_lt_of_ge hki] using hx i
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    intro i
    -- On the head block the dummy inequality is `0 ≤ 0`; on the tail block it is the
    -- original weak inequality.
    by_cases hki : i.1 < k
    · simp [hki]
    · simpa [hki] using hx i (Nat.le_of_not_lt hki)

/-- A negative row certificate for a system with zeroed prefix rows and bounds can be
restricted to a certificate supported on the tail. -/
private lemma tail_certificate_of_zeroed_prefix
    {m n k : ℕ} (a : Fin m → (Fin n → ℝ)) (α : Fin m → ℝ)
    {l : Fin m → ℝ}
    (hl_nonneg : ∀ i : Fin m, 0 ≤ l i)
    (hsum_zero : (∑ i : Fin m, l i • (if i.1 < k then 0 else a i)) = 0)
    (hscalar_neg : (∑ i : Fin m, l i * (if i.1 < k then 0 else α i)) < 0) :
    ∃ lTail : Fin m → ℝ,
      (∀ i : Fin m, 0 ≤ lTail i) ∧
        (∀ i : Fin m, i.1 < k → lTail i = 0) ∧
          (∑ i, lTail i • a i) = 0 ∧ (∑ i, lTail i * α i) < 0 := by
  let lTail : Fin m → ℝ := fun i => if i.1 < k then 0 else l i
  refine ⟨lTail, ?_, ?_, ?_, ?_⟩
  · intro i
    -- Zeroing the head block preserves nonnegativity.
    by_cases hki : i.1 < k
    · simp [lTail, hki]
    · simp [lTail, hki, hl_nonneg]
  · intro i hki
    -- The truncated family is identically zero on the head block.
    simp [lTail, hki]
  · -- The vector sum is unchanged because both the coefficient and the dummy vector vanish
    -- on the head block.
    calc
      ∑ i : Fin m, lTail i • a i
          = ∑ i : Fin m, l i • (if i.1 < k then 0 else a i) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              by_cases hki : i.1 < k
              · simp [lTail, hki]
              · simp [lTail, hki]
      _ = 0 := hsum_zero
  · -- The scalar sum is likewise unchanged after removing the dummy head coordinates.
    calc
      ∑ i : Fin m, lTail i * α i
          = ∑ i : Fin m, l i * (if i.1 < k then 0 else α i) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              by_cases hki : i.1 < k
              · simp [lTail, hki]
              · simp [lTail, hki]
      _ < 0 := hscalar_neg

/-- A feasible tail point is incompatible with a negative row certificate supported on the tail. -/
private lemma tail_certificate_excludes_feasible
    {m n k : ℕ} (a : Fin m → (Fin n → ℝ)) (α : Fin m → ℝ)
    {x : Fin n → ℝ}
    (hx : ∀ i : Fin m, k ≤ i.1 → dotProduct (a i) x ≤ α i)
    {l : Fin m → ℝ}
    (hl_nonneg : ∀ i : Fin m, 0 ≤ l i)
    (hhead_zero : ∀ i : Fin m, i.1 < k → l i = 0)
    (hsum_zero : (∑ i, l i • a i) = 0)
    (hscalar_neg : (∑ i, l i * α i) < 0) : False := by
  have hxDummy :
      ∀ i : Fin m, dotProduct (if i.1 < k then 0 else a i) x ≤ if i.1 < k then 0 else α i := by
    intro i
    -- The dummy head inequalities are automatic; the tail inequalities are the assumed ones.
    by_cases hki : i.1 < k
    · simp [hki]
    · simpa [hki] using hx i (Nat.le_of_not_lt hki)
  have hl_nonneg' : 0 ≤ l := by
    intro i
    exact hl_nonneg i
  have hsumDummy_zero :
      (∑ i : Fin m, l i • (if i.1 < k then 0 else a i)) = 0 := by
    -- Head terms vanish because the certificate is supported on the tail block.
    calc
      ∑ i : Fin m, l i • (if i.1 < k then 0 else a i)
          = ∑ i : Fin m, l i • a i := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              by_cases hki : i.1 < k
              · simp [hki, hhead_zero i hki]
              · simp [hki]
      _ = 0 := hsum_zero
  have hscalarDummy_neg :
      (∑ i : Fin m, l i * (if i.1 < k then 0 else α i)) < 0 := by
    -- The same support argument removes the head block from the scalar combination.
    calc
      ∑ i : Fin m, l i * (if i.1 < k then 0 else α i)
          = ∑ i : Fin m, l i * α i := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              by_cases hki : i.1 < k
              · simp [hki, hhead_zero i hki]
              · simp [hki]
      _ < 0 := hscalar_neg
  -- Apply the already-proved weak Farkas incompatibility to the dummy-head family.
  exact
    Matrix.false_of_feasible_of_negative_row_certificate
      (a := fun i : Fin m => if i.1 < k then 0 else a i)
      (α := fun i : Fin m => if i.1 < k then 0 else α i)
      hxDummy hl_nonneg' hsumDummy_zero hscalarDummy_neg

/-- A weak tail of a finite system is either feasible or has nonnegative multipliers
supported on that tail with zero weighted normal and strictly negative weighted bound.
The two cases are exclusive, and such a certificate exists exactly when the tail is infeasible. -/
theorem weakTail_or_row_certificate
    {m n : ℕ} (a : Fin m → (Fin n → ℝ)) (α : Fin m → ℝ) (k : ℕ)
    (hk_lower : 1 ≤ k) (hk_upper : k ≤ m) :
    let feasibleTail :=
      ∃ x : Fin n → ℝ, ∀ i : Fin m, k ≤ i.1 → dotProduct (a i) x ≤ α i
    let certificateTail :=
      ∃ l : Fin m → ℝ,
        (∀ i : Fin m, 0 ≤ l i) ∧
          (∀ i : Fin m, i.1 < k → l i = 0) ∧
            (∑ i, l i • a i) = 0 ∧ (∑ i, l i * α i) < 0
    (((feasibleTail ∨ certificateTail) ∧ ¬(feasibleTail ∧ certificateTail)) ∧
      ((¬feasibleTail) ↔ certificateTail)) := by
  dsimp
  let aDummy : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i => if i.1 < k then 0 else a i
  let αDummy : Fin m → ℝ := fun i => if i.1 < k then 0 else α i
  have hPrimalIff :
      (∃ x : Fin n → ℝ, ∀ i : Fin m, dotProduct (aDummy i) x ≤ αDummy i) ↔
        ∃ x : Fin n → ℝ, ∀ i : Fin m, k ≤ i.1 → dotProduct (a i) x ≤ α i :=
    feasible_zeroed_prefix_iff a α (k := k)
  have hIff :
      (¬∃ x : Fin n → ℝ, ∀ i : Fin m, k ≤ i.1 → dotProduct (a i) x ≤ α i) ↔
        ∃ l : Fin m → ℝ,
          (∀ i : Fin m, 0 ≤ l i) ∧
            (∀ i : Fin m, i.1 < k → l i = 0) ∧
              (∑ i, l i • a i) = 0 ∧ (∑ i, l i * α i) < 0 := by
    constructor
    · intro h
      obtain ⟨l, hl, hsum, hscalar⟩ :=
        (infeasible_iff_exists_nonneg_row_certificate aDummy αDummy).mp
          (fun hx => h (hPrimalIff.mp hx))
      exact tail_certificate_of_zeroed_prefix a α (k := k) hl hsum hscalar
    · rintro ⟨l, hl, hhead, hsum, hscalar⟩ ⟨x, hx⟩
      exact tail_certificate_excludes_feasible a α (k := k) hx hl hhead hsum hscalar
  refine ⟨⟨?_, fun h => hIff.mpr h.2 h.1⟩, hIff⟩
  by_cases h : ∃ x : Fin n → ℝ, ∀ i : Fin m, k ≤ i.1 → dotProduct (a i) x ≤ α i
  · exact Or.inl h
  · exact Or.inr (hIff.mp h)

/-- A dot-product upper bound and the corresponding upper bound on its negation imply
equality with the original bound. -/
private lemma dotProduct_eq_of_le_of_neg_le
    {m n : ℕ} (a : Fin m → (Fin n → ℝ)) (α : Fin m → ℝ)
    {i : Fin m} {x : Fin n → ℝ}
    (hle : dotProduct (a i) x ≤ α i)
    (hneg : dotProduct (-a i) x ≤ -α i) :
    dotProduct (a i) x = α i := by
  rw [neg_dotProduct, neg_le_neg_iff] at hneg
  exact le_antisymm hle hneg

/-- A system with weak inequalities and equalities is feasible exactly when the augmented
weak system is feasible. The first block imposes the original upper bounds, and the
second block imposes the negated bounds on the equality rows and zero bounds on zero rows elsewhere. -/
private lemma weakEq_augmented_feasible_iff
    {m n : ℕ} (a : Fin m → (Fin n → ℝ)) (α : Fin m → ℝ) (E : Set (Fin m))
    [DecidablePred fun i : Fin m => i ∈ E] :
    let aAug : Fin (m + m) → (Fin n → ℝ) :=
      Fin.append a (fun i => if i ∈ E then -a i else 0)
    let αAug : Fin (m + m) → ℝ :=
      Fin.append α (fun i => if i ∈ E then -α i else 0)
    (∃ x : Fin n → ℝ, ∀ j : Fin (m + m), dotProduct (aAug j) x ≤ αAug j) ↔
      ∃ x : Fin n → ℝ,
        (∀ i : Fin m, i ∉ E → dotProduct (a i) x ≤ α i) ∧
          ∀ i : Fin m, i ∈ E → dotProduct (a i) x = α i := by
  dsimp
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_, ?_⟩
    · intro i hi
      -- The first augmented block is exactly the original weak system.
      simpa using hx (Fin.castAdd m i)
    · intro i hi
      -- On equality indices, the second augmented block supplies the reverse inequality.
      have hle : dotProduct (a i) x ≤ α i := by
        simpa using hx (Fin.castAdd m i)
      have hneg : dotProduct (-a i) x ≤ -α i := by
        have hsecond := hx (Fin.natAdd m i)
        rw [Fin.append_right, Fin.append_right] at hsecond
        simpa only [ite_eq_left hi] using hsecond
      exact dotProduct_eq_of_le_of_neg_le a α hle hneg
  · rintro ⟨x, hxI, hxE⟩
    refine ⟨x, ?_⟩
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro i
      -- The original inequalities come either from the inequality side or from equality.
      by_cases hi : i ∈ E
      · rw [Fin.append_left, Fin.append_left]
        exact le_of_eq (hxE i hi)
      · rw [Fin.append_left, Fin.append_left]
        exact hxI i hi
    · intro i
      -- The duplicated equality block is either the negated equality or a dummy zero row.
      by_cases hi : i ∈ E
      · have hEq : dotProduct (-a i) x = -α i := by
          simpa only [neg_dotProduct] using congrArg Neg.neg (hxE i hi)
        rw [Fin.append_right, Fin.append_right]
        simpa [hi] using le_of_eq hEq
      · rw [Fin.append_right, Fin.append_right]
        simp [hi]

/-- A nonnegative certificate for the system augmented by negated equality rows and
zero padding gives a mixed-sign certificate. Subtracting the second-block weights on
the equality rows preserves the weighted normal and bound. -/
private lemma weakEq_certificate_of_augmented
    {m n : ℕ} (a : Fin m → (Fin n → ℝ)) (α : Fin m → ℝ) (E : Set (Fin m))
    [DecidablePred fun i : Fin m => i ∈ E] :
    let aAug : Fin (m + m) → (Fin n → ℝ) :=
      Fin.append a (fun i => if i ∈ E then -a i else 0)
    let αAug : Fin (m + m) → ℝ :=
      Fin.append α (fun i => if i ∈ E then -α i else 0)
    ∀ μ : Fin (m + m) → ℝ,
      0 ≤ μ →
      (∑ j : Fin (m + m), μ j • aAug j) = 0 →
      (∑ j : Fin (m + m), μ j * αAug j) < 0 →
      ∃ l : Fin m → ℝ,
        (∀ i : Fin m, i ∉ E → 0 ≤ l i) ∧
          (∑ i, l i • a i) = 0 ∧
            (∑ i, l i * α i) < 0 := by
  dsimp
  intro μ hμ_nonneg hsum_zero hscalar_neg
  let l : Fin m → ℝ := fun i =>
    if i ∈ E then μ (Fin.castAdd m i) - μ (Fin.natAdd m i) else μ (Fin.castAdd m i)
  refine ⟨l, ?_, ?_, ?_⟩
  · intro i hi
    -- Away from the equality set, the mixed certificate keeps the original nonnegative
    -- coefficient from the first augmented block.
    simpa [l, hi] using hμ_nonneg (Fin.castAdd m i)
  · -- Compare the summed normals coordinatewise after splitting the augmented sum into blocks.
    ext j
    have hcoord :
        ∑ i : Fin (m + m), μ i * Fin.append a (fun k => if k ∈ E then -a k else 0) i j = 0 := by
      simpa [Finset.sum_apply, smul_eq_mul] using
        congrArg (fun v : Fin n → ℝ => v j) hsum_zero
    have hsum :
        (∑ i : Fin m, l i * a i j) =
          ∑ i : Fin (m + m), μ i * Fin.append a (fun k => if k ∈ E then -a k else 0) i j := by
      rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Fin.append_left, Fin.append_right]
      by_cases hi : i ∈ E <;> simp [l, hi, sub_eq_add_neg, add_mul]
    simpa [Finset.sum_apply, smul_eq_mul] using hsum.trans hcoord
  · -- The same block decomposition transports the weighted bound.
    have hsum :
        (∑ i : Fin m, l i * α i) =
          ∑ i : Fin (m + m), μ i * Fin.append α (fun k => if k ∈ E then -α k else 0) i := by
      rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Fin.append_left, Fin.append_right]
      by_cases hi : i ∈ E <;> simp [l, hi, sub_eq_add_neg, add_mul]
    rw [hsum]
    exact hscalar_neg

/-- A feasible point for a system of weak inequalities and equalities excludes a
certificate with nonnegative weights on the inequality rows, zero weighted normal,
and strictly negative weighted bound. -/
private lemma weakEq_certificate_excludes_feasible
    {m n : ℕ} (a : Fin m → (Fin n → ℝ)) (α : Fin m → ℝ) (E : Set (Fin m))
    {x : Fin n → ℝ}
    (hxI : ∀ i : Fin m, i ∉ E → dotProduct (a i) x ≤ α i)
    (hxE : ∀ i : Fin m, i ∈ E → dotProduct (a i) x = α i)
    {l : Fin m → ℝ}
    (hl_nonneg : ∀ i : Fin m, i ∉ E → 0 ≤ l i)
    (hsum_zero : (∑ i, l i • a i) = 0)
    (hscalar_neg : (∑ i, l i * α i) < 0) : False := by
  classical
  -- Multiply each constraint by its coefficient and sum, using equality on `E`.
  have hweighted :
      ∑ i : Fin m, l i * dotProduct (a i) x ≤ ∑ i : Fin m, l i * α i := by
    refine Finset.sum_le_sum ?_
    intro i hi
    by_cases hEi : i ∈ E
    · simp [hxE i hEi]
    · exact mul_le_mul_of_nonneg_left (hxI i hEi) (hl_nonneg i hEi)
  have hdot_sum :
      ∑ i : Fin m, l i * dotProduct (a i) x = dotProduct (∑ i : Fin m, l i • a i) x := by
    -- The weighted left-hand side is the dot product against the summed normal vector.
    calc
      ∑ i : Fin m, l i * dotProduct (a i) x
          = ∑ i : Fin m, dotProduct (l i • a i) x := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              simp [smul_eq_mul]
      _ = dotProduct (∑ i : Fin m, l i • a i) x := by
            symm
            simpa using
              (sum_dotProduct (s := (Finset.univ : Finset (Fin m)))
                (u := fun i => l i • a i) (v := x))
  have hscalar_nonneg : 0 ≤ ∑ i : Fin m, l i * α i := by
    -- The vanishing normal sum makes the weighted left-hand side equal to zero.
    have hleft_nonneg : 0 ≤ ∑ i : Fin m, l i * dotProduct (a i) x := by
      rw [hdot_sum, hsum_zero]
      simp
    exact le_trans hleft_nonneg hweighted
  linarith

/-- For a finite real linear system with equality rows indexed by `E` and weak inequalities
on the other rows, exactly one of feasibility and a row certificate holds. The certificate
has nonnegative multipliers outside `E`, unrestricted multipliers on `E`, zero weighted
normal, and strictly negative weighted bound. -/
theorem weakEq_or_row_certificate
    {m n : ℕ} (a : Fin m → (Fin n → ℝ)) (α : Fin m → ℝ) (E : Set (Fin m)) :
    let feasible :=
      ∃ x : Fin n → ℝ,
        (∀ i : Fin m, i ∉ E → dotProduct (a i) x ≤ α i) ∧
          ∀ i : Fin m, i ∈ E → dotProduct (a i) x = α i
    let certificate :=
      ∃ l : Fin m → ℝ,
        (∀ i : Fin m, i ∉ E → 0 ≤ l i) ∧
          (∑ i, l i • a i) = 0 ∧
            (∑ i, l i * α i) < 0
    (feasible ∨ certificate) ∧ ¬(feasible ∧ certificate) := by
  classical
  dsimp
  let aAug : Matrix (Fin (m + m)) (Fin n) ℝ :=
    Fin.append a (fun i => if i ∈ E then -a i else 0)
  let αAug : Fin (m + m) → ℝ :=
    Fin.append α (fun i => if i ∈ E then -α i else 0)
  have hPrimalTransport :
      (∃ x : Fin n → ℝ, ∀ j : Fin (m + m), dotProduct (aAug j) x ≤ αAug j) ↔
        ∃ x : Fin n → ℝ,
          (∀ i : Fin m, i ∉ E → dotProduct (a i) x ≤ α i) ∧
            ∀ i : Fin m, i ∈ E → dotProduct (a i) x = α i := by
    -- Transport the augmented primal feasibility statement back to the mixed one.
    simpa [aAug, αAug] using
      (weakEq_augmented_feasible_iff (a := a) (α := α) (E := E))
  refine ⟨?_, ?_⟩
  · by_cases hAug : ∃ x : Fin n → ℝ, ∀ j : Fin (m + m), dotProduct (aAug j) x ≤ αAug j
    · exact Or.inl (hPrimalTransport.mp hAug)
    · obtain ⟨μ, hμ_nonneg, hsum_zero, hscalar_neg⟩ :=
        (infeasible_iff_exists_nonneg_row_certificate aAug αAug).mp hAug
      -- Subtract the weights of the negated equality rows to recover the mixed certificate.
      exact Or.inr
        (weakEq_certificate_of_augmented a α E μ hμ_nonneg hsum_zero hscalar_neg)
  · intro hBoth
    rcases hBoth with ⟨⟨x, hxI, hxE⟩, ⟨l, hl_nonneg, hsum_zero, hscalar_neg⟩⟩
    -- The weighted-sum contradiction proves that the two alternatives are exclusive.
    exact
      weakEq_certificate_excludes_feasible
        a α E hxI hxE hl_nonneg hsum_zero hscalar_neg

end Matrix
