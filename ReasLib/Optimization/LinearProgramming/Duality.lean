/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.EReal.RealBounds
public import ReasLib.Optimization.FourierMotzkin.Iteration
public import ReasLib.Optimization.LinearProgramming
public import ReasLib.Optimization.LinearProgramming.ObjectiveThreshold
import ReasLib.LinearAlgebra.Matrix.MulVecOrder
import ReasLib.Optimization.Farkas
import all ReasLib.Optimization.FourierMotzkin.Iteration
import all ReasLib.Optimization.LinearProgramming

/-!
# Duality for linear programs

For the primal maximization problem with constraints `A *ᵥ x ≤ b`, a
nonnegative dual vector satisfying `u ᵥ* A = c` gives an upper bound on
every primal objective value. When both problems are feasible, they attain
equal optimal values, and complementary slackness characterizes optimal
feasible pairs.

For a feasible primal problem, unboundedness is equivalent to dual
infeasibility and to the existence of an improving recession direction.
The module also compares the extended-real optimal values when just one
side is feasible.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 3.3.
-/

open scoped BigOperators Matrix

public section

namespace LinearProgramming

/-- Every primal-feasible/dual-feasible pair satisfies weak duality. -/
lemma weak_duality_feasible_pair
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    {x : Fin n → ℝ}
    {u : Fin m → ℝ}
    (hx : x ∈ primal_feasible_region A b)
    (hu : u ∈ dual_feasible_region A c) :
    c ⬝ᵥ x ≤ u ⬝ᵥ b := by
  rcases (mem_primal_feasible_region_iff A b x).mp hx with hx_feas
  rcases (mem_dual_feasible_region_iff A c u).mp hu with ⟨hu_eq, hu_nonneg⟩
  -- Rewrite the primal value through the dual equality and compare rowwise.
  calc
    c ⬝ᵥ x = (u ᵥ* A) ⬝ᵥ x := by rw [hu_eq]
    _ = u ⬝ᵥ (A *ᵥ x) := by rw [Matrix.dotProduct_mulVec]
    _ ≤ u ⬝ᵥ b := dotProduct_le_dotProduct_of_nonneg_left hx_feas hu_nonneg

/-- A dual feasible point gives a global upper bound on all primal
objective values. -/
lemma primal_objective_values_bddAbove_of_dual_nonempty
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    (hD : Set.Nonempty (dual_feasible_region A c)) :
    BddAbove (primal_objective_values A b c) := by
  rcases hD with ⟨u, hu⟩
  refine ⟨u ⬝ᵥ b, ?_⟩
  rintro z ⟨x, hx, rfl⟩
  exact weak_duality_feasible_pair A b c hx hu

/-- The dual feasible region is nonempty exactly when every primal
recession direction has nonpositive objective slope. -/
lemma dual_feasible_region_nonempty_iff_nonpositive_on_recession_directions
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin n → ℝ) :
    Set.Nonempty (dual_feasible_region A c) ↔
      ∀ y : Fin n → ℝ, A *ᵥ y ≤ 0 → c ⬝ᵥ y ≤ 0 := by
  simp only [Set.nonempty_def, mem_dual_feasible_region_iff]
  simpa [Matrix.mulVec_transpose, Matrix.vecMul_transpose, dotProduct_comm]
    using feasible_nonnegative_linear_system_iff_nonpositive_row_multipliers Aᵀ c

/-- A feasible point together with a recession direction of positive
objective slope forces the primal objective set to be unbounded above. -/
lemma primal_objective_values_not_bddAbove_of_improving_direction
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    (hP : Set.Nonempty (primal_feasible_region A b))
    {y : Fin n → ℝ}
    (hyA : A *ᵥ y ≤ 0)
    (hyc : 0 < c ⬝ᵥ y) :
    ¬ BddAbove (primal_objective_values A b c) := by
  rcases hP with ⟨x₀, hx₀⟩
  have hx₀_feas := (mem_primal_feasible_region_iff A b x₀).mp hx₀
  intro hbounded
  rcases hbounded with ⟨M, hM⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (M - c ⬝ᵥ x₀) / (c ⬝ᵥ y) < N := by
    exact exists_nat_gt ((M - c ⬝ᵥ x₀) / (c ⬝ᵥ y))
  have hNmul : M - c ⬝ᵥ x₀ < (N : ℝ) * (c ⬝ᵥ y) := by
    exact (div_lt_iff₀ hyc).mp hN
  have hN' : M < c ⬝ᵥ x₀ + (N : ℝ) * (c ⬝ᵥ y) := by
    linarith
  let xN : Fin n → ℝ := x₀ + (N : ℝ) • y
  have hxN : xN ∈ primal_feasible_region A b := by
    rw [mem_primal_feasible_region_iff]
    intro i
    have hyi : (N : ℝ) * (A *ᵥ y) i ≤ 0 := by
      have hNnonneg : 0 ≤ (N : ℝ) := by
        exact_mod_cast Nat.zero_le N
      exact mul_nonpos_of_nonneg_of_nonpos hNnonneg (hyA i)
    calc
      (A *ᵥ xN) i = (A *ᵥ x₀) i + (N : ℝ) * (A *ᵥ y) i := by
        simp [xN, Matrix.mulVec_add, Matrix.mulVec_smul]
      _ ≤ b i + 0 := by
        nlinarith [hx₀_feas i, hyi]
      _ = b i := by
        ring
  have hxN_value : M < c ⬝ᵥ xN := by
    calc
      M < c ⬝ᵥ x₀ + (N : ℝ) * (c ⬝ᵥ y) := hN'
      _ = c ⬝ᵥ xN := by
        simp [xN, dotProduct_add, dotProduct_smul]
  exact (not_lt_of_ge (hM ⟨xN, hxN, rfl⟩)) hxN_value

/-- When the primal region is nonempty, primal unboundedness is equivalent
to the dual feasible region being empty. -/
theorem primal_objective_unbounded_iff_dual_feasible_region_empty
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    (hP : Set.Nonempty (primal_feasible_region A b)) :
    ¬ BddAbove (primal_objective_values A b c) ↔
      dual_feasible_region A c = (∅ : Set (Fin m → ℝ)) := by
  classical
  constructor
  · intro hunbounded
    by_contra hD
    have hDnonempty : Set.Nonempty (dual_feasible_region A c) := by
      rw [← Set.not_nonempty_iff_eq_empty] at hD
      exact not_not.mp hD
    exact hunbounded (primal_objective_values_bddAbove_of_dual_nonempty A b c hDnonempty)
  · intro hD
    have hDempty : ¬ Set.Nonempty (dual_feasible_region A c) := by
      rwa [Set.not_nonempty_iff_eq_empty]
    have hnotforall :
        ¬ ∀ y : Fin n → ℝ, A *ᵥ y ≤ 0 → c ⬝ᵥ y ≤ 0 := by
      intro hforall
      exact hDempty
        ((dual_feasible_region_nonempty_iff_nonpositive_on_recession_directions A c).2 hforall)
    rcases not_forall.mp hnotforall with ⟨y, hy⟩
    rcases Classical.not_imp.mp hy with ⟨hyA, hyc⟩
    exact primal_objective_values_not_bddAbove_of_improving_direction A b c hP hyA
      (lt_of_not_ge hyc)

/-- For a nonempty primal feasible region, the objective values are unbounded above
exactly when some direction `y` satisfies `A *ᵥ y ≤ 0` and has strictly positive objective
slope `c ⬝ᵥ y`. -/
theorem primal_objective_unbounded_iff_exists_improving_direction
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    (hP : Set.Nonempty (primal_feasible_region A b)) :
    ¬ BddAbove (primal_objective_values A b c) ↔
      ∃ y : Fin n → ℝ, A *ᵥ y ≤ 0 ∧ c ⬝ᵥ y > 0 := by
  classical
  constructor
  · intro hunbounded
    by_contra hdir
    have hforall : ∀ y : Fin n → ℝ, A *ᵥ y ≤ 0 → c ⬝ᵥ y ≤ 0 := by
      intro y hyA
      by_contra hyc
      exact hdir ⟨y, hyA, lt_of_not_ge hyc⟩
    have hD : Set.Nonempty (dual_feasible_region A c) :=
      (dual_feasible_region_nonempty_iff_nonpositive_on_recession_directions A c).2 hforall
    exact hunbounded (primal_objective_values_bddAbove_of_dual_nonempty A b c hD)
  · rintro ⟨y, hyA, hyc⟩
    exact primal_objective_values_not_bddAbove_of_improving_direction A b c hP hyA hyc

/-- If a real threshold lies strictly above the primal extended supremum,
then some dual-feasible point has objective value strictly below that threshold. -/
lemma exists_dual_feasible_below_of_lt_primal_sup
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    (hP : Set.Nonempty (primal_feasible_region A b))
    {z : ℝ}
    (hz :
      sSup
          ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) ''
            primal_feasible_region A b) <
        (z : EReal)) :
    ∃ u ∈ dual_feasible_region A c, u ⬝ᵥ b < z := by
  let B := objective_threshold_matrix A c
  let r := objective_threshold_rhs b z
  have h_infeasible : ¬ ∃ x : Fin n → ℝ, B *ᵥ x ≤ r := by
    intro hx
    rcases hx with ⟨x, hx⟩
    have hx_primal : x ∈ primal_feasible_region A b := by
      rw [mem_primal_feasible_region_iff]
      intro i
      simpa [B, r, objective_threshold_matrix, objective_threshold_rhs, Matrix.mulVec, dotProduct]
        using hx i.succ
    have hz_le : z ≤ c ⬝ᵥ x := by
      have h0 : (B *ᵥ x) 0 ≤ r 0 := hx 0
      have h0' : ∑ i, (-c i) * x i ≤ -z := by
        simpa [B, r, objective_threshold_matrix, objective_threshold_rhs, Matrix.mulVec, dotProduct]
          using h0
      have h0'' : -(c ⬝ᵥ x) ≤ -z := by
        simpa [dotProduct, neg_mul, Finset.sum_neg_distrib] using h0'
      have : c ⬝ᵥ x ≥ z := by
        linarith
      exact this
    have hz_le_sup :
        (z : EReal) ≤
          sSup
            ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) ''
              primal_feasible_region A b) := by
      exact (show (z : EReal) ≤ ((c ⬝ᵥ x : ℝ) : EReal) by exact_mod_cast hz_le).trans
        (le_sSup ⟨x, hx_primal, rfl⟩)
    exact (not_le_of_gt hz) hz_le_sup
  obtain ⟨y, hy⟩ := (farkas_lemma_linear_inequalities B r).mp h_infeasible
  let α : ℝ := y 0
  let uRaw : Fin m → ℝ := fun i ↦ y i.succ
  have hα_pos : 0 < α := by
    have hα_nonneg : 0 ≤ α := by
      simpa [α] using hy.nonneg 0
    by_contra hα_not_pos
    have hα_eq : α = 0 := by
      linarith
    have huRaw_cert : IsFarkasCertificate A b uRaw := by
      refine
        { nonneg := ?_
          annihilates := ?_
          negative_rhs := ?_ }
      · intro i
        simpa [uRaw] using hy.nonneg i.succ
      · ext j
        have hj0 : (y ᵥ* B) j = 0 := by
          simpa [B] using congrFun hy.annihilates j
        have hj : -α * c j + (uRaw ᵥ* A) j = 0 := by
          simpa [α, uRaw, B, vecMul_objective_threshold_matrix A c y] using hj0
        simpa [hα_eq] using hj
      · have hy_rhs : -α * z + uRaw ⬝ᵥ b < 0 := by
          simpa [α, uRaw, r, dotProduct_objective_threshold_rhs b z y] using hy.negative_rhs
        simpa [hα_eq] using hy_rhs
    rcases hP with ⟨x, hx⟩
    exact (farkas_certificate_excludes_solution huRaw_cert)
      ⟨x, (mem_primal_feasible_region_iff A b x).mp hx⟩
  have huRaw_eq : uRaw ᵥ* A = α • c := by
    ext j
    have hj0 : (y ᵥ* B) j = 0 := by
      simpa [B] using congrFun hy.annihilates j
    have hj' : -α * c j + (uRaw ᵥ* A) j = 0 := by
      simpa [α, uRaw, B, vecMul_objective_threshold_matrix A c y] using hj0
    have hj'' : (uRaw ᵥ* A) j = α * c j := by
      linarith
    simpa [Pi.smul_apply] using hj''
  let u : Fin m → ℝ := (1 / α) • uRaw
  have hu_mem : u ∈ dual_feasible_region A c := by
    rw [mem_dual_feasible_region_iff]
    constructor
    · calc
        u ᵥ* A = ((1 / α) • uRaw) ᵥ* A := by rfl
        _ = (1 / α) • (uRaw ᵥ* A) := by rw [Matrix.smul_vecMul]
        _ = (1 / α) • (α • c) := by rw [huRaw_eq]
        _ = c := by
          ext j
          simp [hα_pos.ne']
    · intro i
      exact smul_nonneg (one_div_nonneg.mpr hα_pos.le) (hy.nonneg i.succ)
  have hy_rhs : -α * z + uRaw ⬝ᵥ b < 0 := by
    simpa [α, uRaw, r, dotProduct_objective_threshold_rhs] using hy.negative_rhs
  have hu_lt : u ⬝ᵥ b < z := by
    have huRaw_lt : uRaw ⬝ᵥ b < α * z := by
      linarith
    have hu_div : (uRaw ⬝ᵥ b) / α < z := by
      have huRaw_lt' : uRaw ⬝ᵥ b < z * α := by
        simpa [mul_comm] using huRaw_lt
      exact (div_lt_iff₀ hα_pos).2 huRaw_lt'
    have hu_value : u ⬝ᵥ b = (uRaw ⬝ᵥ b) / α := by
      calc
        u ⬝ᵥ b = ((1 / α) • uRaw) ⬝ᵥ b := by rfl
        _ = (1 / α) • (uRaw ⬝ᵥ b) := by rw [smul_dotProduct]
        _ = (uRaw ⬝ᵥ b) / α := by
          simp [div_eq_mul_inv, mul_comm]
    rw [hu_value]
    exact hu_div
  exact ⟨u, hu_mem, hu_lt⟩

/-- When both feasible regions are nonempty, the extended-real primal
supremum equals the extended-real dual infimum. -/
lemma ereal_duality_eq_of_primal_dual_nonempty
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    (hP : Set.Nonempty (primal_feasible_region A b))
    (hD : Set.Nonempty (dual_feasible_region A c)) :
    sSup
        ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) ''
          primal_feasible_region A b) =
      sInf
        ((fun u : Fin m → ℝ ↦ ((u ⬝ᵥ b : ℝ) : EReal)) ''
          dual_feasible_region A c) := by
  let _ := hD
  have hle :
      sSup
          ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) ''
            primal_feasible_region A b) ≤
        sInf
          ((fun u : Fin m → ℝ ↦ ((u ⬝ᵥ b : ℝ) : EReal)) ''
            dual_feasible_region A c) := by
    refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    refine le_sInf ?_
    rintro _ ⟨u, hu, rfl⟩
    exact
      (show ((c ⬝ᵥ x : ℝ) : EReal) ≤ ((u ⬝ᵥ b : ℝ) : EReal) by
        exact_mod_cast weak_duality_feasible_pair A b c hx hu)
  refine le_antisymm hle (le_of_not_gt fun hlt ↦ ?_)
  obtain ⟨z, hz_left, hz_right⟩ := (EReal.lt_iff_exists_real_btwn).mp hlt
  obtain ⟨u, hu, huz⟩ := exists_dual_feasible_below_of_lt_primal_sup A b c hP hz_left
  have hz_lower : (z : EReal) ≤ ((u ⬝ᵥ b : ℝ) : EReal) := by
    exact hz_right.le.trans (sInf_le ⟨u, hu, rfl⟩)
  have huzE : ((u ⬝ᵥ b : ℝ) : EReal) < (z : EReal) := by
    simpa using huz
  exact (not_lt_of_ge hz_lower) huzE

/-- If the primal system is infeasible but the dual region is nonempty,
then the dual objective values are unbounded below. -/
lemma dual_objective_values_not_bddBelow_of_primal_empty
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    (hP : ¬ Set.Nonempty (primal_feasible_region A b))
    (hD : Set.Nonempty (dual_feasible_region A c)) :
    ¬ BddBelow (dual_objective_values A b c) := by
  rcases hD with ⟨u₀, hu₀_mem⟩
  rcases (mem_dual_feasible_region_iff A c u₀).mp hu₀_mem with ⟨hu₀_eq, hu₀_nonneg⟩
  have h_infeasible : ¬ ∃ x : Fin n → ℝ, A *ᵥ x ≤ b := by
    -- Rephrase primal emptiness as infeasibility of the inequality system.
    intro hx
    rcases hx with ⟨x, hx⟩
    exact hP ⟨x, (mem_primal_feasible_region_iff A b x).2 hx⟩
  obtain ⟨y, hy⟩ := (farkas_lemma_linear_inequalities A b).mp h_infeasible
  intro hbounded
  rcases hbounded with ⟨M, hM⟩
  have hyb_neg : y ⬝ᵥ b < 0 := hy.negative_rhs
  have hyb_pos : 0 < -(y ⬝ᵥ b) := by
    linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (u₀ ⬝ᵥ b - M) / (-(y ⬝ᵥ b)) < N := by
    exact exists_nat_gt ((u₀ ⬝ᵥ b - M) / (-(y ⬝ᵥ b)))
  have hNmul : u₀ ⬝ᵥ b - M < (N : ℝ) * (-(y ⬝ᵥ b)) := by
    exact (div_lt_iff₀ hyb_pos).mp hN
  let uN : Fin m → ℝ := u₀ + (N : ℝ) • y
  have huN_mem : uN ∈ dual_feasible_region A c := by
    rw [mem_dual_feasible_region_iff]
    constructor
    · -- Adding a left-kernel certificate preserves the dual equality constraint.
      calc
        uN ᵥ* A = u₀ ᵥ* A + ((N : ℝ) • y) ᵥ* A := by
          simpa [uN] using Matrix.add_vecMul A u₀ ((N : ℝ) • y)
        _ = c + (N : ℝ) • (y ᵥ* A) := by
          rw [Matrix.smul_vecMul, hu₀_eq]
        _ = c := by
          simp [hy.annihilates]
    · -- Nonnegativity is preserved because the Farkas certificate is nonnegative.
      intro i
      have hN_nonneg : 0 ≤ (N : ℝ) := by
        exact_mod_cast Nat.zero_le N
      exact add_nonneg (hu₀_nonneg i) (smul_nonneg hN_nonneg (hy.nonneg i))
  have huN_value :
      uN ⬝ᵥ b = u₀ ⬝ᵥ b + (N : ℝ) * (y ⬝ᵥ b) := by
    -- The dual objective along the ray is affine in the ray parameter.
    calc
      uN ⬝ᵥ b = (u₀ + (N : ℝ) • y) ⬝ᵥ b := by rfl
      _ = u₀ ⬝ᵥ b + ((N : ℝ) • y) ⬝ᵥ b := by
        rw [add_dotProduct]
      _ = u₀ ⬝ᵥ b + (N : ℝ) * (y ⬝ᵥ b) := by
        rw [smul_dotProduct]
        simp [smul_eq_mul]
  have huN_below : uN ⬝ᵥ b < M := by
    -- Choosing `N` large enough forces the objective value below the putative lower bound.
    rw [huN_value]
    linarith
  exact (not_lt_of_ge (hM ⟨uN, huN_mem, rfl⟩)) huN_below

/-- If at least one of the primal and dual feasible regions is nonempty, the extended-real
supremum of the primal objective values equals the extended-real infimum of the dual
objective values. -/
theorem linear_program_duality_eq_except_both_empty
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    (h_nonempty :
      Set.Nonempty (primal_feasible_region A b) ∨
        Set.Nonempty (dual_feasible_region A c)) :
    sSup
        ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) ''
          primal_feasible_region A b) =
      sInf
        ((fun u : Fin m → ℝ ↦ ((u ⬝ᵥ b : ℝ) : EReal)) ''
          dual_feasible_region A c) := by
  by_cases hP : Set.Nonempty (primal_feasible_region A b)
  · by_cases hD : Set.Nonempty (dual_feasible_region A c)
    · exact ereal_duality_eq_of_primal_dual_nonempty A b c hP hD
    · have hD_empty : dual_feasible_region A c = (∅ : Set (Fin m → ℝ)) := by
        rwa [Set.not_nonempty_iff_eq_empty] at hD
      have hPrimalUnbounded : ¬ BddAbove (primal_objective_values A b c) := by
        rw [primal_objective_unbounded_iff_dual_feasible_region_empty A b c hP]
        exact hD_empty
      have hPrimalTop :
          sSup
              ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) ''
                primal_feasible_region A b) = ⊤ := by
        -- With a feasible primal point, dual emptiness forces primal unboundedness.
        simpa [primal_objective_values, Set.image_image] using
          EReal.sSup_image_coe_eq_top_of_not_bddAbove hPrimalUnbounded
      have hDualTop :
          sInf
              ((fun u : Fin m → ℝ ↦ ((u ⬝ᵥ b : ℝ) : EReal)) ''
                dual_feasible_region A c) = ⊤ := by
        -- The empty dual feasible region gives the convention `min ∅ = +∞`.
        simp [hD_empty]
      exact hPrimalTop.trans hDualTop.symm
  · have hP_empty : primal_feasible_region A b = (∅ : Set (Fin n → ℝ)) := by
      rwa [Set.not_nonempty_iff_eq_empty] at hP
    have hD : Set.Nonempty (dual_feasible_region A c) := by
      rcases h_nonempty with hP' | hD'
      · exact False.elim (hP hP')
      · exact hD'
    have hDualUnbounded : ¬ BddBelow (dual_objective_values A b c) :=
      dual_objective_values_not_bddBelow_of_primal_empty A b c hP hD
    have hPrimalBot :
        sSup
            ((fun x : Fin n → ℝ ↦ ((c ⬝ᵥ x : ℝ) : EReal)) ''
              primal_feasible_region A b) = ⊥ := by
      -- The empty primal feasible region gives the convention `max ∅ = -∞`.
      simp [hP_empty]
    have hDualBot :
        sInf
            ((fun u : Fin m → ℝ ↦ ((u ⬝ᵥ b : ℝ) : EReal)) ''
              dual_feasible_region A c) = ⊥ := by
      -- The Farkas certificate produces a dual-feasible ray with objective tending to `-∞`.
      simpa [dual_objective_values, Set.image_image] using
        EReal.sInf_image_coe_eq_bot_of_not_bddBelow hDualUnbounded
    exact hPrimalBot.trans hDualBot.symm

/-- Every primal-feasible point yields an augmented feasible point at its
objective value. -/
private lemma augmented_objective_system_feasible_of_primal_feasible
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    {x : Fin n → ℝ}
    (hx : x ∈ primal_feasible_region A b) :
    augmented_objective_matrix A c *ᵥ Fin.cons (c ⬝ᵥ x) x ≤ augmented_objective_rhs b := by
  -- Package the augmented row split once, then specialize it at `z = c ⬝ᵥ x`.
  exact (augmented_objective_feasible_iff A b c (c ⬝ᵥ x) x).2 ⟨hx, le_rfl⟩

/-- Every feasible augmented point is bounded above by every dual-feasible
objective value. -/
private lemma augmented_objective_level_le_of_dual_feasible
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    {z : ℝ}
    {x : Fin n → ℝ}
    {u : Fin m → ℝ}
    (hAug : augmented_objective_matrix A c *ᵥ Fin.cons z x ≤ augmented_objective_rhs b)
    (hu : u ∈ dual_feasible_region A c) :
    z ≤ u ⬝ᵥ b := by
  rcases (augmented_objective_feasible_iff A b c z x).1 hAug with ⟨hx_feas, hz⟩
  exact hz.trans (weak_duality_feasible_pair A b c hx_feas hu)

/-- A primal feasible point gives a global lower bound on all dual
objective values. -/
lemma dual_objective_values_bddBelow_of_primal_nonempty
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    (hP : Set.Nonempty (primal_feasible_region A b)) :
    BddBelow (dual_objective_values A b c) := by
  rcases hP with ⟨x, hx⟩
  refine ⟨c ⬝ᵥ x, ?_⟩
  rintro z ⟨u, hu, rfl⟩
  -- The same weak-duality inequality gives the lower bound in the dual objective set.
  exact weak_duality_feasible_pair A b c hx hu

/-- After `k` Fourier eliminations on the augmented objective system,
exactly `n - k` primal coordinates remain alongside the distinguished objective coordinate `z`. -/
private lemma augmented_objective_stage_dim_eq_tail_succ
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin n → ℝ)
    {k : ℕ}
    (hk : k ≤ n) :
    fourier_stage_dim (augmented_objective_matrix A c) k = (n - k) + 1 := by
  -- The augmented system starts with `n + 1` variables, so after `k` eliminations one
  -- objective coordinate and `n - k` primal coordinates remain.
  rw [fourier_stage_dim_eq]
  omega

/-- One Fourier step on the augmented objective system removes exactly the
last remaining primal coordinate while keeping the objective coordinate `z` fixed. -/
private lemma augmented_objective_stage_succ_feasible_iff_exists_last
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    {k : ℕ}
    (hk : k < n)
    (z : ℝ)
    (x : Fin (n - (k + 1)) → ℝ) :
    let M := augmented_objective_matrix A c
    let d := augmented_objective_rhs b
    let hDim : fourier_stage_dim M k = ((n - (k + 1)) + 1) + 1 := by
      calc
        fourier_stage_dim M k = (n - k) + 1 :=
          augmented_objective_stage_dim_eq_tail_succ A c (Nat.le_of_lt hk)
        _ = ((n - (k + 1)) + 1) + 1 := by omega
    let hNext : fourier_stage_dim M (k + 1) = (n - (k + 1)) + 1 :=
      augmented_objective_stage_dim_eq_tail_succ A c (Nat.succ_le_of_lt hk)
    fourier_stage_matrix M (k + 1) *ᵥ
        cast (congrArg (fun t ↦ Fin t → ℝ) hNext.symm) (Fin.cons z x) ≤
      fourier_stage_rhs M d (k + 1) ↔
      ∃ t : ℝ,
        fourier_stage_matrix M k *ᵥ
            cast (congrArg (fun t ↦ Fin t → ℝ) hDim.symm) (Fin.cons z (Fin.snoc x t)) ≤
          fourier_stage_rhs M d k := by
  -- Use the owner one-step feasibility theorem and undo only the column cast.
  dsimp
  let M := augmented_objective_matrix A c
  let d := augmented_objective_rhs b
  let hDim : fourier_stage_dim M k = ((n - (k + 1)) + 1) + 1 := by
    calc
      fourier_stage_dim M k = (n - k) + 1 :=
        augmented_objective_stage_dim_eq_tail_succ A c (Nat.le_of_lt hk)
      _ = ((n - (k + 1)) + 1) + 1 := by omega
  let hNext : fourier_stage_dim M (k + 1) = (n - (k + 1)) + 1 :=
    augmented_objective_stage_dim_eq_tail_succ A c (Nat.succ_le_of_lt hk)
  let Mk : Matrix (fourier_stage_row M k) (Fin (((n - (k + 1)) + 1) + 1)) ℝ :=
    cast
      (congrArg
        (fun t ↦ Matrix (fourier_stage_row M k) (Fin t) ℝ)
        hDim)
      (fourier_stage_matrix M k)
  calc
    fourier_stage_matrix M (k + 1) *ᵥ
        cast (congrArg (fun t ↦ Fin t → ℝ) hNext.symm) (Fin.cons z x) ≤
      fourier_stage_rhs M d (k + 1)
      ↔
        fourier_step_matrix Mk *ᵥ Fin.cons z x ≤
          fourier_step_rhs Mk (fourier_stage_rhs M d k) := by
            simpa [Mk, hDim, hNext] using
              fourier_stage_succ_feasibility_iff M d hDim hNext (Fin.cons z x)
    _ ↔ ∃ t : ℝ, Mk *ᵥ Fin.snoc (Fin.cons z x) t ≤ fourier_stage_rhs M d k := by
          simpa [satisfies_fourier_motzkin_step] using
            fourier_motzkin_step_iff_exists_last_coordinate
              Mk
              (fourier_stage_rhs M d k)
              (Fin.cons z x)
    _ ↔ ∃ t : ℝ,
          fourier_stage_matrix M k *ᵥ
              cast (congrArg (fun t ↦ Fin t → ℝ) hDim.symm) (Fin.cons z (Fin.snoc x t)) ≤
            fourier_stage_rhs M d k := by
          refine exists_congr ?_
          intro t
          -- Undo the stage-`k` matrix cast after rebuilding the full `(z, x, t)` tuple.
          have hcons :
              Fin.cons z (Fin.snoc x t) =
                Fin.snoc (α := fun _ ↦ ℝ) (Fin.cons z x) t := by
            simpa using (Fin.cons_snoc_eq_snoc_cons (β := ℝ) z x t)
          simpa [Mk, hcons] using
            Matrix.cast_mulVec_le_iff
              hDim
              (fourier_stage_matrix M k)
              (fourier_stage_rhs M d k)
              (Fin.snoc (α := fun _ ↦ ℝ) (Fin.cons z x) t)

/-- When one more primal coordinate remains, the tail length at stage `k`
is the successor of the tail length at stage `k + 1`. -/
private lemma augmented_objective_tail_succ_eq
    {n k : ℕ}
    (hk : k < n) :
    n - k = (n - (k + 1)) + 1 := by
  -- This is the arithmetic normalization needed to split a stage-`k` tail witness by `Fin.snoc`.
  omega

/-- Casting a `Fin.cons` vector across a tail-length equality is the same
as fixing the first coordinate and casting only the tail. -/
private lemma cast_fin_cons_eq
    {p q : ℕ}
    (h : p = q)
    (z : ℝ)
    (x : Fin p → ℝ) :
    cast (congrArg (fun t ↦ Fin (t + 1) → ℝ) h) (Fin.cons z x) =
      Fin.cons z (cast (congrArg (fun t ↦ Fin t → ℝ) h) x) := by
  -- Eliminate the dimension equality so both sides reduce to the same tuple.
  cases h
  rfl

/-- After `k` elimination steps, feasibility of the stage-`k` augmented
system at objective level `z` is equivalent to feasibility of the original augmented system at the
same level. -/
private lemma augmented_objective_stage_feasible_iff_original
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    (z : ℝ) :
    ∀ {k : ℕ}, (hk : k ≤ n) →
      let M := augmented_objective_matrix A c
      let d := augmented_objective_rhs b
      let hDim : fourier_stage_dim M k = (n - k) + 1 :=
        augmented_objective_stage_dim_eq_tail_succ A c hk
      (∃ x : Fin (n - k) → ℝ,
          fourier_stage_matrix M k *ᵥ
              cast (congrArg (fun t ↦ Fin t → ℝ) hDim.symm) (Fin.cons z x) ≤
            fourier_stage_rhs M d k) ↔
        ∃ x : Fin n → ℝ, M *ᵥ Fin.cons z x ≤ d := by
  -- Peel off one surviving primal coordinate at each successor stage, while the
  -- distinguished objective coordinate `z` stays in the first position throughout.
  intro k hk
  induction k with
  | zero =>
      -- Stage `0` is the original augmented system, so only the dimension cast disappears.
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨x, hx⟩
      · rintro ⟨x, hx⟩
        exact ⟨x, hx⟩
  | succ k ih =>
      have hklt : k < n := Nat.lt_of_succ_le hk
      have hkle : k ≤ n := Nat.le_of_lt hklt
      have htail : n - k = (n - (k + 1)) + 1 :=
        augmented_objective_tail_succ_eq hklt
      constructor
      · rintro ⟨x, hx⟩
        have hx' :
            fourier_stage_matrix (augmented_objective_matrix A c) (k + 1) *ᵥ
                cast
                  (congrArg
                    (fun t ↦ Fin t → ℝ)
                    (augmented_objective_stage_dim_eq_tail_succ A c
                      (k := k + 1) hk).symm)
                  (Fin.cons z x) ≤
              fourier_stage_rhs (augmented_objective_matrix A c) (augmented_objective_rhs b)
                (k + 1) := by
          -- Reexpress the witness in the exact public successor-stage shape.
          simpa using hx
        rcases
            (augmented_objective_stage_succ_feasible_iff_exists_last A b c hklt z x).1 hx'
          with ⟨last, hlast⟩
        have hprev :
            fourier_stage_matrix (augmented_objective_matrix A c) k *ᵥ
                cast
                  (congrArg
                    (fun t ↦ Fin t → ℝ)
                    (augmented_objective_stage_dim_eq_tail_succ A c
                      (k := k) hkle).symm)
                  (Fin.cons z
                    (cast
                      (congrArg (fun t ↦ Fin t → ℝ) htail.symm)
                      (Fin.snoc x last))) ≤
              fourier_stage_rhs (augmented_objective_matrix A c) (augmented_objective_rhs b) k := by
          -- Normalize the arithmetic tail equality so the stage-`k` witness matches the induction
          -- hypothesis exactly.
          have hconsCast :
              Fin.cons z
                  (cast
                    (congrArg (fun t ↦ Fin t → ℝ) htail.symm)
                    (Fin.snoc x last)) =
                cast
                  (congrArg (fun t ↦ Fin (t + 1) → ℝ) htail.symm)
                  (Fin.cons z (Fin.snoc x last)) := by
            symm
            exact cast_fin_cons_eq htail.symm z (Fin.snoc x last)
          simpa [htail, hconsCast] using hlast
        exact (ih hkle).mp ⟨
          cast
            (congrArg (fun t ↦ Fin t → ℝ) htail.symm)
            (Fin.snoc x last),
          hprev
        ⟩
      · rintro hx
        rcases (ih hkle).mpr hx with ⟨w, hw⟩
        let w' : Fin ((n - (k + 1)) + 1) → ℝ :=
          cast (congrArg (fun t ↦ Fin t → ℝ) htail) w
        let x : Fin (n - (k + 1)) → ℝ := fun i ↦ w' i.castSucc
        let last : ℝ := w' (Fin.last (n - (k + 1)))
        have hsnoc : Fin.snoc x last = w' := by
          -- Decompose the casted stage-`k` tail witness into its tail and last coordinate.
          exact Fin.snoc_init_self (α := fun _ ↦ ℝ) w'
        have hw_tail :
            cast (congrArg (fun t ↦ Fin t → ℝ) htail.symm) (Fin.snoc x last) = w := by
          -- Casting the reconstructed `Fin.snoc` witness back recovers the original stage-`k`
          -- tail witness.
          simpa [w'] using congrArg
            (cast (congrArg (fun t ↦ Fin t → ℝ) htail.symm))
            hsnoc
        have hw_cast :
            fourier_stage_matrix (augmented_objective_matrix A c) k *ᵥ
                cast
                  (congrArg
                    (fun t ↦ Fin t → ℝ)
                    (augmented_objective_stage_dim_eq_tail_succ A c
                      (k := k) hkle).symm)
                  (Fin.cons z
                    (cast
                      (congrArg (fun t ↦ Fin t → ℝ) htail.symm)
                      (Fin.snoc x last))) ≤
              fourier_stage_rhs (augmented_objective_matrix A c) (augmented_objective_rhs b) k := by
          -- Rewrite the induction witness into the `Fin.snoc` form consumed by one more Fourier
          -- elimination step.
          simpa [hw_tail] using hw
        have hnext :
            fourier_stage_matrix (augmented_objective_matrix A c) (k + 1) *ᵥ
                cast
                  (congrArg
                    (fun t ↦ Fin t → ℝ)
                    (augmented_objective_stage_dim_eq_tail_succ A c
                      (k := k + 1) hk).symm)
                  (Fin.cons z x) ≤
              fourier_stage_rhs (augmented_objective_matrix A c) (augmented_objective_rhs b)
                (k + 1) := by
          -- One more successor-stage equivalence removes exactly the recovered last coordinate.
          have hconsCast :
              Fin.cons z
                  (cast
                    (congrArg (fun t ↦ Fin t → ℝ) htail.symm)
                    (Fin.snoc x last)) =
                cast
                  (congrArg (fun t ↦ Fin (t + 1) → ℝ) htail.symm)
                  (Fin.cons z (Fin.snoc x last)) := by
            symm
            exact cast_fin_cons_eq htail.symm z (Fin.snoc x last)
          have hw_step :
              fourier_stage_matrix (augmented_objective_matrix A c) k *ᵥ
                  cast
                    (congrArg
                      (fun t ↦ Fin t → ℝ)
                      (let M := augmented_objective_matrix A c
                       calc
                         fourier_stage_dim M k = (n - k) + 1 :=
                           augmented_objective_stage_dim_eq_tail_succ A c hkle
                         _ = ((n - (k + 1)) + 1) + 1 := by omega).symm)
                    (Fin.cons z (Fin.snoc x last)) ≤
                fourier_stage_rhs
                  (augmented_objective_matrix A c)
                  (augmented_objective_rhs b)
                  k := by
            -- Undo the tail cast so the witness is in the exact shape expected by the step lemma.
            simpa [htail, hconsCast] using hw_cast
          exact (augmented_objective_stage_succ_feasible_iff_exists_last A b c hklt z x).2
            ⟨last, hw_step⟩
        exact ⟨x, by simpa using hnext⟩

/-- Once the remaining tail has dimension zero, every terminal witness
rewrites to the canonical one-variable vector after transporting both sides to the same stage
dimension. -/
private lemma terminalTailCast_eq_canonical
    {d n : ℕ}
    (hTail : d = (n - n) + 1)
    (hTerminal : d = 1)
    (z : ℝ)
    (x : Fin (n - n) → ℝ) :
    cast (congrArg (fun t ↦ Fin t → ℝ) hTail.symm) (Fin.cons z x) =
      cast (congrArg (fun t ↦ Fin t → ℝ) hTerminal.symm) (fun _ : Fin 1 ↦ z) := by
  -- First collapse the zero-dimensional tail to the unique one-coordinate terminal vector.
  have hCollapse :
      cast (congrArg (fun t ↦ Fin t → ℝ) (by simp : (n - n) + 1 = 1)) (Fin.cons z x) =
        (fun _ : Fin 1 ↦ z) := by
    apply cast_eq_iff_heq.mpr
    let hOne : Fin ((n - n) + 1) = Fin 1 := by
      simp
    refine Function.hfunext hOne ?_
    intro i j hij
    fin_cases j
    have hi0 : (i : ℕ) = 0 := Fin.val_eq_val_of_heq hij
    cases i using Fin.cases with
    | zero =>
        simp
    | succ i =>
        exfalso
        simp at hi0
  have hTailToTerminal : d = 1 := by
    simpa using hTail
  -- After identifying the ambient dimension with `1`, the collapse lemma is exactly the goal.
  subst hTailToTerminal
  simpa using hCollapse

/-- The original augmented system at level `z` is feasible exactly when
the terminal one-variable Fourier stage is feasible at the same `z`. -/
lemma augmented_objective_system_feasible_iff_terminal_stage
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    (z : ℝ) :
    let M := augmented_objective_matrix A c
    let d := augmented_objective_rhs b
    let hTerminal : fourier_stage_dim M n = 1 :=
      by
        rw [fourier_stage_dim_eq]
        omega
    (∃ x : Fin n → ℝ, M *ᵥ Fin.cons z x ≤ d) ↔
      fourier_stage_matrix M n *ᵥ
          cast (congrArg (fun t ↦ Fin t → ℝ) hTerminal.symm) (fun _ : Fin 1 ↦ z) ≤
        fourier_stage_rhs M d n := by
  -- Package the full elimination chain once, then specialize it at the
  -- terminal stage where the tail vector has dimension zero.
  dsimp
  let M := augmented_objective_matrix A c
  let d := augmented_objective_rhs b
  let hTail : fourier_stage_dim M n = (n - n) + 1 :=
    augmented_objective_stage_dim_eq_tail_succ A c (le_rfl : n ≤ n)
  let hTerminal : fourier_stage_dim M n = 1 := by
    simpa using hTail
  have hStage :
      (∃ x : Fin n → ℝ, M *ᵥ Fin.cons z x ≤ d) ↔
        ∃ x : Fin (n - n) → ℝ,
          fourier_stage_matrix M n *ᵥ
              cast
                  (congrArg (fun t ↦ Fin t → ℝ)
                    hTail.symm)
                  (Fin.cons z x) ≤
            fourier_stage_rhs M d n := by
    -- Specializing the stage-feasibility theorem at `k = n` reduces the original system to the
    -- terminal stage with a zero-dimensional tail.
    simpa [M, d] using
      (augmented_objective_stage_feasible_iff_original A b c z (k := n) (le_rfl : n ≤ n)).symm
  have hTerminalVec :
      (∃ x : Fin (n - n) → ℝ,
          fourier_stage_matrix M n *ᵥ
              cast
                  (congrArg (fun t ↦ Fin t → ℝ)
                    hTail.symm)
                  (Fin.cons z x) ≤
            fourier_stage_rhs M d n) ↔
        fourier_stage_matrix M n *ᵥ
            cast (congrArg (fun t ↦ Fin t → ℝ) hTerminal.symm) (fun _ : Fin 1 ↦ z) ≤
          fourier_stage_rhs M d n := by
    constructor
    · rintro ⟨x, hx⟩
      -- The terminal tail has type `Fin 0 → ℝ`, so every witness collapses to the constant
      -- one-coordinate vector carrying only `z`.
      simpa [terminalTailCast_eq_canonical hTail hTerminal z x] using hx
    · intro hx
      -- Conversely, the canonical terminal vector induces the unique `Fin 0` tail witness.
      refine ⟨fun _ ↦ 0, ?_⟩
      simpa [terminalTailCast_eq_canonical hTail hTerminal z (fun _ ↦ 0)] using hx
  -- Compose the full elimination equivalence with the terminal-vector normalization.
  exact hStage.trans hTerminalVec

/-- A nonnegative multiplier for the augmented objective system
specializes to a dual-feasible vector once the first objective column is normalized to `1`. -/
private lemma augmentedMultiplierToDualWitness
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    {y : Fin (m + 1) → ℝ}
    {β : ℝ}
    (hy_nonneg : 0 ≤ y)
    (hy_row : y ᵥ* augmented_objective_matrix A c = Fin.cons 1 0)
    (hy_rhs : y ⬝ᵥ augmented_objective_rhs b = β) :
    let u : Fin m → ℝ := fun i ↦ y i.succ
    u ∈ dual_feasible_region A c ∧ u ⬝ᵥ b = β := by
  let u : Fin m → ℝ := fun i ↦ y i.succ
  have hy_zero : y 0 = 1 := by
    -- The objective column of the augmented matrix records the leading multiplier directly.
    have h0 := congrFun hy_row 0
    simpa [augmented_objective_matrix, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] using h0
  have hu_row : u ᵥ* A = c := by
    ext j
    -- The successor columns encode the original row equation after removing the objective entry.
    have hj := congrFun hy_row j.succ
    have hj' : -(y 0) * c j + (u ᵥ* A) j = 0 := by
      simpa [u, augmented_objective_matrix, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
        using hj
    rw [hy_zero] at hj'
    linarith
  have hu_rhs : u ⬝ᵥ b = β := by
    -- The augmented right-hand side has zero in the objective row, so only the tail contributes.
    calc
      u ⬝ᵥ b = y ⬝ᵥ augmented_objective_rhs b := by
        simp [u, augmented_objective_rhs, dotProduct, Fin.sum_univ_succ]
      _ = β := hy_rhs
  have hu_mem : u ∈ dual_feasible_region A c := by
    -- Tail coordinates inherit nonnegativity and the row equation from the augmented multiplier.
    exact (mem_dual_feasible_region_iff A c u).2 ⟨hu_row, fun i ↦ hy_nonneg i.succ⟩
  exact ⟨hu_mem, hu_rhs⟩

end LinearProgramming

section

open LinearProgramming

/-- If the primal feasible region
`P = {x | A *ᵥ x ≤ b}` and the dual feasible region `D = {u | u ᵥ* A = c ∧ 0 ≤ u}` are both
nonempty, then there are feasible points `x* ∈ P` and `u* ∈ D` with matching objective value,
and those values realize the primal maximum and dual minimum. -/
lemma exists_optimal_primal_dual_pair
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    (hP : Set.Nonempty (primal_feasible_region A b))
    (hD : Set.Nonempty (dual_feasible_region A c)) :
    ∃ xStar ∈ primal_feasible_region A b,
      ∃ uStar ∈ dual_feasible_region A c,
        c ⬝ᵥ xStar = uStar ⬝ᵥ b ∧
          IsGreatest (primal_objective_values A b c) (c ⬝ᵥ xStar) ∧
          IsLeast (dual_objective_values A b c) (uStar ⬝ᵥ b) := by
  let M := augmented_objective_matrix A c
  let d := augmented_objective_rhs b
  let hTerminal : fourier_stage_dim M n = 1 := by
    simpa [M] using augmented_objective_stage_dim_eq_tail_succ A c (k := n) (le_rfl : n ≤ n)
  let B : Matrix (fourier_stage_row M n) (Fin 1) ℝ :=
    cast
      (congrArg (fun t ↦ Matrix (fourier_stage_row M n) (Fin t) ℝ) hTerminal)
      (fourier_stage_matrix M n)
  have hterminalFeasible_iff :
      ∀ z : ℝ,
        B *ᵥ (fun _ : Fin 1 ↦ z) ≤ fourier_stage_rhs M d n ↔
          ∃ x : Fin n → ℝ, M *ᵥ Fin.cons z x ≤ d := by
    intro z
    -- Move the terminal-stage cast into the vector and then use the full elimination theorem.
    calc
      B *ᵥ (fun _ : Fin 1 ↦ z) ≤ fourier_stage_rhs M d n ↔
          fourier_stage_matrix M n *ᵥ
              cast (congrArg (fun t ↦ Fin t → ℝ) hTerminal.symm) (fun _ : Fin 1 ↦ z) ≤
            fourier_stage_rhs M d n := by
              simpa [B] using
                Matrix.cast_mulVec_le_iff
                  hTerminal
                  (fourier_stage_matrix M n)
                  (fourier_stage_rhs M d n)
                  (fun _ : Fin 1 ↦ z)
      _ ↔ ∃ x : Fin n → ℝ, M *ᵥ Fin.cons z x ≤ d := by
            simpa [M, d] using (augmented_objective_system_feasible_iff_terminal_stage A b c z).symm
  have hterminalNonempty :
      Set.Nonempty {z : ℝ | B *ᵥ (fun _ : Fin 1 ↦ z) ≤ fourier_stage_rhs M d n} := by
    rcases hP with ⟨x₀, hx₀⟩
    refine ⟨c ⬝ᵥ x₀, ?_⟩
    -- A primal-feasible point is feasible for the augmented system at its own objective value.
    exact (hterminalFeasible_iff (c ⬝ᵥ x₀)).2 ⟨x₀,
      augmented_objective_system_feasible_of_primal_feasible A b c hx₀⟩
  have hterminalBddAbove :
      BddAbove {z : ℝ | B *ᵥ (fun _ : Fin 1 ↦ z) ≤ fourier_stage_rhs M d n} := by
    rcases hD with ⟨u₀, hu₀⟩
    refine ⟨u₀ ⬝ᵥ b, ?_⟩
    rintro z hz
    rcases (hterminalFeasible_iff z).1 hz with ⟨x, hx⟩
    -- Every terminal feasible level is bounded above by every dual-feasible value.
    exact augmented_objective_level_le_of_dual_feasible A b c hx hu₀
  rcases
      exists_isGreatest_one_variable_system_of_nonempty_bddAbove
        B
        (fourier_stage_rhs M d n)
        hterminalNonempty
        hterminalBddAbove with
    ⟨h, hh_pos, hgreatest⟩
  let zStar : ℝ := fourier_stage_rhs M d n h / B h 0
  have hzStar_mem :
      B *ᵥ (fun _ : Fin 1 ↦ zStar) ≤ fourier_stage_rhs M d n := hgreatest.1
  rcases (hterminalFeasible_iff zStar).1 hzStar_mem with ⟨xStar, hxAugStar⟩
  have hxStarData := (augmented_objective_feasible_iff A b c zStar xStar).1 hxAugStar
  have hxStar : xStar ∈ primal_feasible_region A b := hxStarData.1
  have hzStar_le : zStar ≤ c ⬝ᵥ xStar := hxStarData.2
  have hxStar_terminal :
      B *ᵥ (fun _ : Fin 1 ↦ c ⬝ᵥ xStar) ≤ fourier_stage_rhs M d n := by
    -- Reinsert the primal optimizer candidate into the terminal-stage equivalence.
    exact (hterminalFeasible_iff (c ⬝ᵥ xStar)).2 ⟨xStar,
      augmented_objective_system_feasible_of_primal_feasible A b c hxStar⟩
  have hxStar_le : c ⬝ᵥ xStar ≤ zStar := hgreatest.2 hxStar_terminal
  have hvalueStar : c ⬝ᵥ xStar = zStar := le_antisymm hxStar_le hzStar_le
  have hAugNonempty :
      Set.Nonempty {w : Fin (n + 1) → ℝ | M *ᵥ w ≤ d} := by
    rcases hP with ⟨x₀, hx₀⟩
    refine ⟨Fin.cons (c ⬝ᵥ x₀) x₀, ?_⟩
    exact augmented_objective_system_feasible_of_primal_feasible A b c hx₀
  have hvalidAug :
      ∀ ⦃w : Fin (n + 1) → ℝ⦄, w ∈ {w : Fin (n + 1) → ℝ | M *ᵥ w ≤ d} →
        (Fin.cons (1 : ℝ) (0 : Fin n → ℝ)) ⬝ᵥ w ≤ zStar := by
    intro w hw
    let z : ℝ := w 0
    let x : Fin n → ℝ := fun i ↦ w i.succ
    have hw_eq : Fin.cons z x = w := by
      ext i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j
        rfl
    have hz_terminal :
        B *ᵥ (fun _ : Fin 1 ↦ z) ≤ fourier_stage_rhs M d n := by
      -- Any augmented-feasible point yields a terminal-feasible objective level.
      exact (hterminalFeasible_iff z).2 ⟨x, by simpa [z, x, hw_eq, M, d] using hw⟩
    have hz_le_star : z ≤ zStar := hgreatest.2 hz_terminal
    -- The distinguished coefficient vector extracts the objective coordinate `z`.
    simpa [z, dotProduct, Fin.sum_univ_succ] using hz_le_star
  obtain ⟨y, hy_nonneg, hy_row, hy_rhs_le⟩ :=
    exists_nonneg_row_multiplier_of_valid_inequality
      M
      d
      (Fin.cons (1 : ℝ) (0 : Fin n → ℝ))
      zStar
      hAugNonempty
      hvalidAug
  let uStar : Fin m → ℝ := fun i ↦ y i.succ
  have huStar_pkg :
      uStar ∈ dual_feasible_region A c ∧ uStar ⬝ᵥ b = y ⬝ᵥ d := by
    -- Normalize the augmented multiplier by discarding the objective coordinate.
    simpa [uStar, d] using
      augmentedMultiplierToDualWitness
        A
        b
        c
        hy_nonneg
        hy_row
        (β := y ⬝ᵥ d)
        rfl
  have huStar : uStar ∈ dual_feasible_region A c := huStar_pkg.1
  have huStar_eq_rhs : uStar ⬝ᵥ b = y ⬝ᵥ d := huStar_pkg.2
  have huStar_le : uStar ⬝ᵥ b ≤ zStar := by
    calc
      uStar ⬝ᵥ b = y ⬝ᵥ d := huStar_eq_rhs
      _ ≤ zStar := hy_rhs_le
  have hweakStar : c ⬝ᵥ xStar ≤ uStar ⬝ᵥ b :=
    weak_duality_feasible_pair A b c hxStar huStar
  have huStar_le_value : uStar ⬝ᵥ b ≤ c ⬝ᵥ xStar := by
    simpa [hvalueStar] using huStar_le
  have hvalue : c ⬝ᵥ xStar = uStar ⬝ᵥ b := le_antisymm hweakStar huStar_le_value
  have hprimalGreatest :
      IsGreatest (primal_objective_values A b c) (c ⬝ᵥ xStar) := by
    refine ⟨⟨xStar, hxStar, rfl⟩, ?_⟩
    rintro z ⟨x, hx, rfl⟩
    -- Weak duality against the chosen dual optimizer bounds every primal value above by `zStar`.
    calc
      c ⬝ᵥ x ≤ uStar ⬝ᵥ b := weak_duality_feasible_pair A b c hx huStar
      _ = c ⬝ᵥ xStar := hvalue.symm
  have hdualLeast :
      IsLeast (dual_objective_values A b c) (uStar ⬝ᵥ b) := by
    refine ⟨⟨uStar, huStar, rfl⟩, ?_⟩
    rintro z ⟨u, hu, rfl⟩
    -- The same equality turns weak duality with the chosen primal optimizer into a lower bound.
    calc
      uStar ⬝ᵥ b = c ⬝ᵥ xStar := hvalue.symm
      _ ≤ u ⬝ᵥ b := weak_duality_feasible_pair A b c hxStar hu
  exact ⟨xStar, hxStar, uStar, huStar, hvalue, hprimalGreatest, hdualLeast⟩

/-- If the primal feasible region
`P = {x | A *ᵥ x ≤ b}` and the dual feasible region `D = {u | u ᵥ* A = c ∧ 0 ≤ u}` are both
nonempty, then strong duality holds: the primal optimal value equals the dual optimal value. -/
theorem linear_programming_duality_optimal_value_eq
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ) :
    linear_programming_strong_duality A b c := by
  intro hP hD
  rcases exists_optimal_primal_dual_pair A b c hP hD with
    ⟨xStar, hxStar, uStar, huStar, hvalue, hprimal, hdual⟩
  -- The shared optimal pair identifies both the primal supremum and the dual infimum.
  calc
    sSup (primal_objective_values A b c) = c ⬝ᵥ xStar := hprimal.csSup_eq
    _ = uStar ⬝ᵥ b := hvalue
    _ = sInf (dual_objective_values A b c) := hdual.csInf_eq.symm

/-- If the primal feasible region
`P = {x | A *ᵥ x ≤ b}` and the dual feasible region `D = {u | u ᵥ* A = c ∧ 0 ≤ u}` are both
nonempty, then the primal maximum is attained at some feasible point `x* ∈ P`. -/
theorem linear_programming_duality_primal_optimum_exists
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    (hP : Set.Nonempty (primal_feasible_region A b))
    (hD : Set.Nonempty (dual_feasible_region A c)) :
    ∃ xStar ∈ primal_feasible_region A b,
      IsGreatest (primal_objective_values A b c) (c ⬝ᵥ xStar) := by
  rcases exists_optimal_primal_dual_pair A b c hP hD with
    ⟨xStar, hxStar, uStar, huStar, hvalue, hprimal, hdual⟩
  -- The stronger helper already packages the primal optimizer and its maximality proof.
  exact ⟨xStar, hxStar, hprimal⟩

/-- If the primal feasible region
`P = {x | A *ᵥ x ≤ b}` and the dual feasible region `D = {u | u ᵥ* A = c ∧ 0 ≤ u}` are both
nonempty, then the dual minimum is attained at some feasible point `u* ∈ D`. -/
theorem linear_programming_duality_dual_optimum_exists
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    (hP : Set.Nonempty (primal_feasible_region A b))
    (hD : Set.Nonempty (dual_feasible_region A c)) :
    ∃ uStar ∈ dual_feasible_region A c,
      IsLeast (dual_objective_values A b c) (uStar ⬝ᵥ b) := by
  rcases exists_optimal_primal_dual_pair A b c hP hD with
    ⟨xStar, hxStar, uStar, huStar, hvalue, hprimal, hdual⟩
  -- The same stronger helper also packages the dual minimizer and its optimality proof.
  exact ⟨uStar, huStar, hdual⟩

end

namespace LinearProgramming

/-- For feasible points `xStar ∈ P = {x | A *ᵥ x ≤ b}` and
`uStar ∈ D = {u | u ᵥ* A = c ∧ 0 ≤ u}`, primal optimality of `xStar` and dual optimality of
`uStar` are equivalent to the complementary slackness equations
`uStar i * ((A i) ⬝ᵥ xStar - b i) = 0` for all `i`. -/
public theorem complementary_slackness
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    (xStar : Fin n → ℝ)
    (uStar : Fin m → ℝ)
    (hx : xStar ∈ primal_feasible_region A b)
    (hu : uStar ∈ dual_feasible_region A c) :
    (IsGreatest (primal_objective_values A b c) (c ⬝ᵥ xStar) ∧
      IsLeast (dual_objective_values A b c) (uStar ⬝ᵥ b)) ↔
      ∀ i : Fin m, uStar i * ((A i) ⬝ᵥ xStar - b i) = 0 := by
  rcases (mem_primal_feasible_region_iff A b xStar).mp hx with hx_feas
  rcases (mem_dual_feasible_region_iff A c uStar).mp hu with ⟨hu_eq, hu_nonneg⟩
  constructor
  · rintro ⟨hprimal, hdual⟩ i
    have hvalue : c ⬝ᵥ xStar = uStar ⬝ᵥ b := by
      have hstrong :=
        linear_programming_duality_optimal_value_eq A b c ⟨xStar, hx⟩ ⟨uStar, hu⟩
      calc
        c ⬝ᵥ xStar = sSup (primal_objective_values A b c) := hprimal.csSup_eq.symm
        _ = sInf (dual_objective_values A b c) := hstrong
        _ = uStar ⬝ᵥ b := hdual.csInf_eq
    have hslack_dot_zero : uStar ⬝ᵥ (b - A *ᵥ xStar) = 0 := by
      calc
        uStar ⬝ᵥ (b - A *ᵥ xStar) = uStar ⬝ᵥ b - (uStar ⬝ᵥ (A *ᵥ xStar)) := by
          rw [dotProduct_sub]
        _ = uStar ⬝ᵥ b - c ⬝ᵥ xStar := by
          rw [Matrix.dotProduct_mulVec uStar A xStar, hu_eq]
        _ = 0 := by
          rw [hvalue, sub_self]
    have hsum_zero :
        ∑ j : Fin m, uStar j * (b j - (A *ᵥ xStar) j) = 0 := by
      simpa [dotProduct] using hslack_dot_zero
    have hterm_zero :
        ∀ j : Fin m, uStar j * (b j - (A *ᵥ xStar) j) = 0 := by
      have hzero_on_univ :
          ∀ j ∈ (Finset.univ : Finset (Fin m)), uStar j * (b j - (A *ᵥ xStar) j) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ ↦ mul_nonneg (hu_nonneg j) (sub_nonneg.mpr (hx_feas j)))).1 hsum_zero
      intro j
      exact hzero_on_univ j (Finset.mem_univ j)
    by_cases huj : uStar i = 0
    · simp [huj]
    · have hslack_zero : b i - (A *ᵥ xStar) i = 0 :=
        (mul_eq_zero.mp (hterm_zero i)).resolve_left huj
      have hrow_eq : (A *ᵥ xStar) i - b i = 0 := by
        linarith
      change uStar i * ((A *ᵥ xStar) i - b i) = 0
      simp [hrow_eq]
  · intro hslack
    have hsum_zero : ∑ i : Fin m, uStar i * ((A i) ⬝ᵥ xStar - b i) = 0 := by
      simp [hslack]
    have hslack_dot_zero : uStar ⬝ᵥ (A *ᵥ xStar - b) = 0 := by
      simpa [dotProduct, Matrix.mulVec] using hsum_zero
    have hsub_eq : uStar ⬝ᵥ (A *ᵥ xStar) - uStar ⬝ᵥ b = 0 := by
      simpa [dotProduct_sub] using hslack_dot_zero
    have hvalue : c ⬝ᵥ xStar = uStar ⬝ᵥ b := by
      calc
        c ⬝ᵥ xStar = uStar ⬝ᵥ A *ᵥ xStar := by
          rw [Matrix.dotProduct_mulVec uStar A xStar, hu_eq]
        _ = uStar ⬝ᵥ b := by
          linarith
    constructor
    · refine ⟨⟨xStar, hx, rfl⟩, ?_⟩
      rintro y ⟨x, hx', rfl⟩
      calc
        c ⬝ᵥ x ≤ uStar ⬝ᵥ b := weak_duality_feasible_pair A b c hx' hu
        _ = c ⬝ᵥ xStar := hvalue.symm
    · refine ⟨⟨uStar, hu, rfl⟩, ?_⟩
      rintro y ⟨u, hu', rfl⟩
      calc
        uStar ⬝ᵥ b = c ⬝ᵥ xStar := hvalue.symm
        _ ≤ u ⬝ᵥ b := weak_duality_feasible_pair A b c hx hu'

/-- For a finite real linear program with a nonempty dual feasible region, the primal objective
supremum equals the dual objective infimum. If the primal region is empty, both real extrema
are zero by the conventions for an empty supremum and an unbounded-below infimum. -/
public theorem primalSup_eq_dualInf_of_dualNonempty
    {r d : ℕ}
    (A : Matrix (Fin r) (Fin d) ℝ)
    (rhs : Fin r → ℝ)
    (obj : Fin d → ℝ)
    (hDual : (dual_feasible_region A obj).Nonempty) :
    sSup (primal_objective_values A rhs obj) =
      sInf (dual_objective_values A rhs obj) := by
  by_cases hPrimal : (primal_feasible_region A rhs).Nonempty
  · exact (linear_programming_strong_duality_iff A rhs obj).mp
      (linear_programming_duality_optimal_value_eq A rhs obj) hPrimal hDual
  · have hPrimalEmpty : primal_feasible_region A rhs = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hPrimal
    have hDualUnbounded : ¬ BddBelow (dual_objective_values A rhs obj) :=
      dual_objective_values_not_bddBelow_of_primal_empty A rhs obj hPrimal hDual
    rw [primal_objective_values, hPrimalEmpty, Set.image_empty, Real.sSup_empty,
      Real.sInf_of_not_bddBelow hDualUnbounded]

end LinearProgramming
