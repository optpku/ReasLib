/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.ConvexProgram.KuhnTucker
public import ReasLib.Analysis.Convex.Subdifferential.DirectionalMinorant
public import ReasLib.Analysis.Convex.FunctionOn
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Right-hand-side perturbations of convex programs

The perturbation function sends a vector of right-hand sides for the inequality
and equality constraints to the infimum of the objective over the resulting
feasible set. Its value at zero is the original optimal value. When that value
is finite, a vector is a Kuhn–Tucker multiplier exactly when its negative
defines a global affine lower support of the perturbation function at zero.

The module also defines relative-interior feasibility with strict inequalities
on the nonaffine constraints and gives consequences for the perturbation value.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 28.
-/

public section

open scoped BigOperators Pointwise

namespace BookOrdinaryConvexProgram

/-- Shifting an inequality constraint by a perturbation component preserves convexity on the
ambient constraint set. -/
private lemma convexOn_shiftedInequality
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (u : Fin m → ℝ) :
    ∀ i : Fin r,
      ConvexOn ℝ P.constraintSet
        (fun x ↦ P.inequalityConstraint i x - P.inequalityMultipliers u i) := by
  intro i
  -- Subtracting a fixed perturbation component is just addition of a constant, so convexity is
  -- preserved on the same ambient constraint set.
  simp only [sub_eq_add_neg]
  exact (P.inequalityConstraint_convexOn i).add_const (-P.inequalityMultipliers u i)

/-- Shifting an equality constraint by a perturbation component preserves affinity on the ambient
constraint set. -/
private lemma affineOn_shiftedEquality
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (u : Fin m → ℝ) :
    ∀ i : Fin (m - r),
      AffineOnSet (Fin n → ℝ) P.constraintSet
        (fun x ↦ P.equalityConstraint i x - P.equalityMultipliers u i) := by
  intro i
  rcases P.equalityConstraint_affineOn i with ⟨a, ha⟩
  -- Subtract the constant perturbation from the affine representative witnessing affinity on
  -- `P.constraintSet`.
  refine ⟨a - AffineMap.const ℝ (Fin n → ℝ) (P.equalityMultipliers u i), ?_⟩
  intro x hx
  simp [ha hx]

/-- For each perturbation vector `u = (v₁, …, vₘ) ∈ ℝ^m`, the perturbed
problem `(P_u)` is the ordinary convex program with the same objective `f₀` and ambient set `C`,
but whose constraints are `fᵢ(x) ≤ vᵢ` for `i = 1, …, r` and `fᵢ(x) = vᵢ` for
`i = r + 1, …, m`, encoded by shifting the corresponding constraint functions by the components
of `u`. -/
@[expose] def perturbedProblem {n m r : ℕ}
    (P : BookOrdinaryConvexProgram n m r) (u : Fin m → ℝ) : BookOrdinaryConvexProgram n m r :=
  { constraintSet := P.constraintSet
    objective := P.objective
    inequalityConstraint := fun i x ↦ P.inequalityConstraint i x - P.inequalityMultipliers u i
    equalityConstraint := fun i x ↦ P.equalityConstraint i x - P.equalityMultipliers u i
    inequalityCount_le_constraintCount := P.inequalityCount_le_constraintCount
    convex_constraintSet := P.convex_constraintSet
    objective_convexOn := P.objective_convexOn
    inequalityConstraint_convexOn := by exact convexOn_shiftedInequality P u
    equalityConstraint_affineOn := by exact affineOn_shiftedEquality P u }

/-- A point is feasible for a perturbed program exactly when it lies in the ambient set
and satisfies the original constraints with right-hand sides from the perturbation vector. -/
theorem mem_perturbedFeasibleSet_iff {n m r : ℕ}
    (P : BookOrdinaryConvexProgram n m r) (u : Fin m → ℝ) (x : Fin n → ℝ) :
    x ∈ (P.perturbedProblem u).feasibleSet ↔
      x ∈ P.constraintSet ∧
        (∀ i : Fin r, P.inequalityConstraint i x ≤ P.inequalityMultipliers u i) ∧
        (∀ j : Fin (m - r), P.equalityConstraint j x = P.equalityMultipliers u j) := by
  simp only [feasibleSet, Set.mem_ofPred_eq, perturbedProblem, sub_nonpos, sub_eq_zero]

/-- The perturbation function of an ordinary convex program `(P)` sends a
perturbation vector `u = (v₁, …, vₘ)` to the optimal value of the perturbed problem `(P_u)`,
equivalently to the infimum of `f₀(x)` over `x ∈ C` satisfying `fᵢ(x) ≤ vᵢ` for `i = 1, …, r`
and `fᵢ(x) = vᵢ` for `i = r + 1, …, m`, with value `+∞` when the constraints are infeasible. -/
@[expose] noncomputable def perturbationFunction {n m r : ℕ}
    (P : BookOrdinaryConvexProgram n m r) : (Fin m → ℝ) → EReal :=
  fun u ↦ (P.perturbedProblem u).optimalValue

/-- The zero perturbation recovers the original optimal value. -/
lemma perturbationFunction_zero
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) :
    P.perturbationFunction 0 = P.optimalValue := by
  -- Unfolding the zero perturbation identifies the perturbed feasible set with the original one.
  simp [BookOrdinaryConvexProgram.perturbationFunction, BookOrdinaryConvexProgram.optimalValue,
    BookOrdinaryConvexProgram.perturbedProblem, BookOrdinaryConvexProgram.feasibleSet,
    BookOrdinaryConvexProgram.inequalityMultipliers, BookOrdinaryConvexProgram.equalityMultipliers]

/-- Split the dot product of the multiplier and perturbation vectors into its inequality and equality
coordinates. -/
lemma sum_mul_split
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda u : Fin m → ℝ) :
    (∑ i : Fin m, lambda i * u i) =
      (∑ i : Fin r, P.inequalityMultipliers lambda i * P.inequalityMultipliers u i) +
        ∑ j : Fin (m - r), P.equalityMultipliers lambda j * P.equalityMultipliers u j := by
  -- Reindex the full pairing along `m = r + (m - r)` so `Fin.sum_univ_add` can split it into
  -- the head inequality block and the tail equality block.
  let h : r + (m - r) = m := Nat.add_sub_of_le P.inequalityCount_le_constraintCount
  let g : Fin (r + (m - r)) → ℝ := fun k ↦ lambda (Fin.cast h k) * u (Fin.cast h k)
  have hcastsum :
      (∑ k : Fin (r + (m - r)), g k) = ∑ i : Fin m, lambda i * u i := by
    refine Fintype.sum_equiv (Fin.castOrderIso h).toEquiv g
      (fun i : Fin m ↦ lambda i * u i) ?_
    intro k
    simp [g]
  have hsum :
      (∑ i : Fin m, lambda i * u i) =
        (∑ i : Fin r, g (Fin.castAdd (m - r) i)) +
          ∑ j : Fin (m - r), g (Fin.natAdd r j) := by
    calc
      ∑ i : Fin m, lambda i * u i = ∑ k : Fin (r + (m - r)), g k := hcastsum.symm
      _ = (∑ i : Fin r, g (Fin.castAdd (m - r) i)) +
            ∑ j : Fin (m - r), g (Fin.natAdd r j) := Fin.sum_univ_add g
  -- Unfolding the head and tail coordinates identifies the two summands with the perturbation
  -- components defined from `lambda` and `u`.
  unfold BookOrdinaryConvexProgram.inequalityMultipliers
    BookOrdinaryConvexProgram.equalityMultipliers
  rw [hsum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) rfl
  intro i _
  have hi : Fin.cast h (Fin.castAdd (m - r) i) =
      Fin.castLE P.inequalityCount_le_constraintCount i := Fin.ext rfl
  change lambda (Fin.cast h (Fin.castAdd (m - r) i)) *
      u (Fin.cast h (Fin.castAdd (m - r) i)) =
    lambda (Fin.castLE P.inequalityCount_le_constraintCount i) *
      u (Fin.castLE P.inequalityCount_le_constraintCount i)
  rw [hi]

/-- A single-inequality relaxation leaves every equality perturbation
coordinate equal to zero. -/
private lemma equalityBlock_singleInequality_eq_zero
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (i : Fin r) (t : ℝ) :
    let u : Fin m → ℝ :=
      fun k ↦ if k = Fin.castLE P.inequalityCount_le_constraintCount i then t else 0
    ∀ j : Fin (m - r), P.equalityMultipliers u j = 0 := by
  intro u j
  -- Tail indices land at values at least `r`, whereas the selected inequality index is strictly
  -- less than `r`; this makes the defining equality test impossible.
  have hneq :
      Fin.cast (Nat.add_sub_of_le P.inequalityCount_le_constraintCount) (Fin.natAdd r j) ≠
        Fin.castLE P.inequalityCount_le_constraintCount i := by
    intro hEq
    have hge :
        r ≤ (Fin.cast (Nat.add_sub_of_le P.inequalityCount_le_constraintCount)
          (Fin.natAdd r j)).1 := by
      simp
    have hlt : (Fin.castLE P.inequalityCount_le_constraintCount i).1 < r := by
      exact i.is_lt
    rw [hEq] at hge
    exact not_le_of_gt hlt hge
  -- After unfolding the equality perturbation, the impossible branch disappears and the value is
  -- exactly zero.
  simp [BookOrdinaryConvexProgram.equalityMultipliers, u, Function.comp, hneq]

/-- The pairing of a single-coordinate inequality relaxation picks out
the corresponding inequality multiplier multiplied by the relaxation amount. -/
private lemma sum_mul_singleInequality
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ)
    (i : Fin r) (t : ℝ) :
    let u : Fin m → ℝ :=
      fun k ↦ if k = Fin.castLE P.inequalityCount_le_constraintCount i then t else 0
    (∑ k : Fin m, lambda k * u k) = P.inequalityMultipliers lambda i * t := by
  intro u
  -- First split the full pairing into its inequality and equality blocks.
  rw [sum_mul_split P lambda u]
  have hineq :
      (∑ j : Fin r, P.inequalityMultipliers lambda j * P.inequalityMultipliers u j) =
        P.inequalityMultipliers lambda i * t := by
    -- On the inequality block, only the `i`-th perturbation coordinate is nonzero.
    rw [Finset.sum_eq_single i]
    · simp [BookOrdinaryConvexProgram.inequalityMultipliers,
        u, Function.comp]
    · intro j _hj hji
      have hcast :
          Fin.castLE P.inequalityCount_le_constraintCount j ≠
            Fin.castLE P.inequalityCount_le_constraintCount i := by
        intro hEq
        apply hji
        exact Fin.castLE_injective P.inequalityCount_le_constraintCount hEq
      simp [BookOrdinaryConvexProgram.inequalityMultipliers, u, Function.comp, hcast]
    · simp [BookOrdinaryConvexProgram.inequalityMultipliers, u, Function.comp]
  have heq :
      ∑ j : Fin (m - r), P.equalityMultipliers lambda j * P.equalityMultipliers u j = 0 := by
    -- The equality block vanishes because the relaxation changed only one inequality coordinate.
    refine Finset.sum_eq_zero ?_
    intro j hj
    rw [equalityBlock_singleInequality_eq_zero
      P i t j]
    ring
  linarith

/-- Perturbed feasibility bounds the Kuhn--Tucker objective by the
original objective plus the dot product of the multiplier and perturbation vectors. -/
lemma kuhnTuckerObjective_le_of_perturbedFeasible
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ)
    {u : Fin m → ℝ} {x : Fin n → ℝ} (hx : x ∈ (P.perturbedProblem u).feasibleSet)
    (hlambda_nonneg : ∀ i : Fin r, 0 ≤ P.inequalityMultipliers lambda i) :
    ((P.kuhnTuckerObjective lambda x : ℝ) : EReal) ≤
      (((P.objective x + ∑ i : Fin m, lambda i * u i) : ℝ) : EReal) := by
  obtain ⟨_, hxIneq, hxEq⟩ := (P.mem_perturbedFeasibleSet_iff u x).1 hx
  -- The inequality contribution is monotone under the nonnegative multipliers.
  have hineq_sum_le :
      ∑ i : Fin r, P.inequalityMultipliers lambda i * P.inequalityConstraint i x ≤
        ∑ i : Fin r, P.inequalityMultipliers lambda i * P.inequalityMultipliers u i := by
    refine Finset.sum_le_sum ?_
    intro i hi
    exact mul_le_mul_of_nonneg_left (hxIneq i) (hlambda_nonneg i)
  -- The equality contribution matches the perturbation coordinates exactly.
  have heq_sum_eq :
      ∑ j : Fin (m - r), P.equalityMultipliers lambda j * P.equalityConstraint j x =
        ∑ j : Fin (m - r), P.equalityMultipliers lambda j * P.equalityMultipliers u j := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    simp [hxEq j]
  -- Split the full pairing into the inequality and equality coordinates.
  have hpairing_split :
      (∑ i : Fin m, lambda i * u i) =
        (∑ i : Fin r, P.inequalityMultipliers lambda i * P.inequalityMultipliers u i) +
          ∑ j : Fin (m - r), P.equalityMultipliers lambda j * P.equalityMultipliers u j := by
    exact sum_mul_split P lambda u
  -- After expanding the definition, only these two constraint sums need comparison.
  have hreal :
      P.kuhnTuckerObjective lambda x ≤ P.objective x + ∑ i : Fin m, lambda i * u i := by
    unfold BookOrdinaryConvexProgram.kuhnTuckerObjective
    rw [hpairing_split]
    linarith
  exact_mod_cast hreal

/-- Relaxing a single inequality constraint cannot increase the
perturbation value. -/
private lemma perturbation_le_zero_of_singleRelaxation
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (i : Fin r) (t : ℝ) (ht : 0 ≤ t) :
    let u : Fin m → ℝ :=
      fun k ↦ if k = Fin.castLE P.inequalityCount_le_constraintCount i then t else 0
    P.perturbationFunction u ≤ P.perturbationFunction 0 := by
  intro u
  -- Every original feasible point stays feasible after relaxing one inequality coordinate.
  have hsubset : P.feasibleSet ⊆ (P.perturbedProblem u).feasibleSet := by
    intro x hx
    rcases hx with ⟨hxC, hxIneq, hxEq⟩
    refine ⟨hxC, ?_, ?_⟩
    · intro j
      by_cases hji : j = i
      · subst hji
        simp [BookOrdinaryConvexProgram.perturbedProblem,
          BookOrdinaryConvexProgram.inequalityMultipliers, u]
        exact le_trans (hxIneq j) ht
      · have hcast : Fin.castLE P.inequalityCount_le_constraintCount j ≠
            Fin.castLE P.inequalityCount_le_constraintCount i := by
          intro h
          apply hji
          exact Fin.castLE_injective P.inequalityCount_le_constraintCount h
        have huj_zero : P.inequalityMultipliers u j = 0 := by
          simp [BookOrdinaryConvexProgram.inequalityMultipliers, u, hcast]
        simpa [BookOrdinaryConvexProgram.perturbedProblem, huj_zero] using hxIneq j
    · intro j
      have huj_zero : P.equalityMultipliers u j = 0 := by
        simpa using
          equalityBlock_singleInequality_eq_zero P i t j
      simpa [BookOrdinaryConvexProgram.perturbedProblem, huj_zero] using hxEq j
  -- The relaxed feasible image contains the original feasible image, so its infimum is no larger.
  rw [perturbationFunction_zero P,
    BookOrdinaryConvexProgram.perturbationFunction, BookOrdinaryConvexProgram.optimalValue]
  refine sInf_le_sInf ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hsubset hx, rfl⟩

/-- A global perturbation lower support gives a pointwise lower bound
for the Kuhn--Tucker objective on the ambient constraint set. -/
private lemma le_kuhnTuckerObjective_of_perturbation_support
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ)
    (hbound : ∀ u : Fin m → ℝ,
      P.perturbationFunction u + (((∑ i : Fin m, lambda i * u i) : ℝ) : EReal) ≥
        P.perturbationFunction 0)
    {x : Fin n → ℝ} (hx : x ∈ P.constraintSet) :
    P.perturbationFunction 0 ≤ ((P.kuhnTuckerObjective lambda x : ℝ) : EReal) := by
  let u : Fin m → ℝ :=
    Fin.append (fun i : Fin r ↦ P.inequalityConstraint i x)
      (fun j : Fin (m - r) ↦ P.equalityConstraint j x) ∘
        Fin.cast (Nat.add_sub_of_le P.inequalityCount_le_constraintCount).symm
  -- Match the perturbation coordinates to the constraint values of `x`.
  have hx_perturbed : x ∈ (P.perturbedProblem u).feasibleSet := by
    refine ⟨hx, ?_, ?_⟩
    · intro i
      simp [BookOrdinaryConvexProgram.perturbedProblem,
        BookOrdinaryConvexProgram.inequalityMultipliers, u]
    · intro j
      simp [BookOrdinaryConvexProgram.perturbedProblem,
        BookOrdinaryConvexProgram.equalityMultipliers, u]
  -- Since `x` is feasible for this perturbed problem, its objective bounds the perturbation value.
  have hu_le : P.perturbationFunction u ≤ ((P.objective x : ℝ) : EReal) := by
    rw [BookOrdinaryConvexProgram.perturbationFunction, BookOrdinaryConvexProgram.optimalValue]
    exact sInf_le ⟨x, hx_perturbed, rfl⟩
  -- The pairing with the matched perturbation is exactly the correction term in the
  -- Kuhn--Tucker objective.
  have hpairing_split :
      (∑ i : Fin m, lambda i * u i) =
        (∑ i : Fin r, P.inequalityMultipliers lambda i * P.inequalityConstraint i x) +
          ∑ j : Fin (m - r), P.equalityMultipliers lambda j * P.equalityConstraint j x := by
    simpa [u, BookOrdinaryConvexProgram.inequalityMultipliers,
      BookOrdinaryConvexProgram.equalityMultipliers, Function.comp] using
      sum_mul_split P lambda u
  have hbound_x :
      P.perturbationFunction 0 ≤
        P.perturbationFunction u + (((∑ i : Fin m, lambda i * u i) : ℝ) : EReal) := by
    simpa using hbound u
  have hupper_x :
      P.perturbationFunction u + (((∑ i : Fin m, lambda i * u i) : ℝ) : EReal) ≤
        (((P.objective x + ∑ i : Fin m, lambda i * u i) : ℝ) : EReal) := by
    simpa [add_comm, add_left_comm, add_assoc] using
      (show P.perturbationFunction u + (((∑ i : Fin m, lambda i * u i) : ℝ) : EReal) ≤
          ((P.objective x : ℝ) : EReal) + (((∑ i : Fin m, lambda i * u i) : ℝ) : EReal) from by
        simpa [add_comm, add_left_comm, add_assoc] using
          add_le_add_right hu_le (((∑ i : Fin m, lambda i * u i) : ℝ) : EReal))
  have hrealize :
      (((P.objective x + ∑ i : Fin m, lambda i * u i) : ℝ) : EReal) =
        ((P.kuhnTuckerObjective lambda x : ℝ) : EReal) := by
    congr 1
    unfold BookOrdinaryConvexProgram.kuhnTuckerObjective
    rw [hpairing_split]
    ring
  exact le_trans hbound_x (hupper_x.trans_eq hrealize)

/-- If the perturbation value at zero is `v`, a global affine lower support of the
value function gives the same lower bound for the objective at every perturbed-feasible point. -/
lemma perturbedFeasible_lowerBound_of_support
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) {v : ℝ} (lambda : Fin m → ℝ)
    (hp0_eq_v : P.perturbationFunction 0 = (v : EReal))
    (hsupport :
      ∀ u : Fin m → ℝ,
        P.perturbationFunction u + (((∑ i : Fin m, lambda i * u i) : ℝ) : EReal) ≥
          P.perturbationFunction 0) :
    ∀ u : Fin m → ℝ, ∀ x : Fin n → ℝ,
      x ∈ (P.perturbedProblem u).feasibleSet →
        v ≤ P.objective x + ∑ i : Fin m, lambda i * u i := by
  intro u x hx
  have hu_le : P.perturbationFunction u ≤ ((P.objective x : ℝ) : EReal) := by
    -- Any point feasible for `(P_u)` contributes an upper bound to the infimum defining
    -- `P.perturbationFunction u`.
    rw [BookOrdinaryConvexProgram.perturbationFunction, BookOrdinaryConvexProgram.optimalValue]
    exact sInf_le ⟨x, hx, rfl⟩
  have hupper :
      P.perturbationFunction u + (((∑ i : Fin m, lambda i * u i) : ℝ) : EReal) ≤
        (((P.objective x + ∑ i : Fin m, lambda i * u i) : ℝ) : EReal) := by
    -- Add the same perturbation pairing to the objective upper bound coming from `x`.
    simpa [add_assoc, add_left_comm, add_comm] using
      (show P.perturbationFunction u + (((∑ i : Fin m, lambda i * u i) : ℝ) : EReal) ≤
          ((P.objective x : ℝ) : EReal) + (((∑ i : Fin m, lambda i * u i) : ℝ) : EReal) from by
        simpa [add_assoc, add_left_comm, add_comm] using
          add_le_add_right hu_le ((((∑ i : Fin m, lambda i * u i) : ℝ)) : EReal))
  have hv_le :
      (v : EReal) ≤ (((P.objective x + ∑ i : Fin m, lambda i * u i) : ℝ) : EReal) := by
    -- Chain the support inequality with the infimum upper bound contributed by the chosen
    -- perturbed-feasible point.
    calc
      (v : EReal) = P.perturbationFunction 0 := hp0_eq_v.symm
      _ ≤ P.perturbationFunction u + (((∑ i : Fin m, lambda i * u i) : ℝ) : EReal) := by
          simpa using hsupport u
      _ ≤ (((P.objective x + ∑ i : Fin m, lambda i * u i) : ℝ) : EReal) := hupper
  exact EReal.coe_le_coe_iff.1 hv_le

/-- If the perturbation value at zero is `v`, a lower bound by `v` for every perturbed-feasible
objective plus the multiplier–perturbation pairing gives affine lower support of the value function. -/
lemma perturbationSupport_of_perturbedFeasible_lowerBound
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) {v : ℝ} (lambda : Fin m → ℝ)
    (hp0_eq_v : P.perturbationFunction 0 = (v : EReal))
    (hlower :
      ∀ u : Fin m → ℝ, ∀ x : Fin n → ℝ,
        x ∈ (P.perturbedProblem u).feasibleSet →
          v ≤ P.objective x + ∑ i : Fin m, lambda i * u i) :
    ∀ u : Fin m → ℝ,
      P.perturbationFunction u + (((∑ i : Fin m, lambda i * u i) : ℝ) : EReal) ≥
        P.perturbationFunction 0 := by
  intro u
  let c : ℝ := ∑ i : Fin m, lambda i * u i
  have hshift : ((v - c : ℝ) : EReal) ≤ P.perturbationFunction u := by
    -- Show that `v - ⟪lambda, u⟫` is a lower bound for every objective value attained on the
    -- perturbed feasible set, then pass to the infimum.
    rw [BookOrdinaryConvexProgram.perturbationFunction, BookOrdinaryConvexProgram.optimalValue]
    refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    have hreal : v - c ≤ P.objective x := by
      have hreal' : v ≤ P.objective x + c := by
        simpa [c] using hlower u x hx
      linarith
    change ((v - c : ℝ) : EReal) ≤ ((P.objective x : ℝ) : EReal)
    exact_mod_cast hreal
  have hv_le : (v : EReal) ≤ P.perturbationFunction u + (c : EReal) := by
    -- Adding the pairing back recovers the desired affine lower support at the perturbation `u`.
    have htmp :
        (((v - c : ℝ) : EReal) + (c : EReal)) ≤ P.perturbationFunction u + (c : EReal) := by
      simpa [add_comm, add_left_comm, add_assoc] using add_le_add_right hshift (c : EReal)
    have hleft : (((v - c : ℝ) : EReal) + (c : EReal)) = (v : EReal) := by
      exact_mod_cast sub_add_cancel v c
    rw [hleft] at htmp
    exact htmp
  calc
    P.perturbationFunction 0 = (v : EReal) := hp0_eq_v
    _ ≤ P.perturbationFunction u + (c : EReal) := hv_le
    _ = P.perturbationFunction u + (((∑ i : Fin m, lambda i * u i) : ℝ) : EReal) := by
        rfl

/-- An ambient lower bound for the Kuhn–Tucker objective with nonnegative inequality
multipliers bounds the objective plus the multiplier–perturbation pairing at every
perturbed-feasible point. -/
lemma perturbedFeasible_lowerBound_of_kuhnTucker
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) {v : ℝ} (lambda : Fin m → ℝ)
    (hlambda_nonneg : ∀ i : Fin r, 0 ≤ P.inequalityMultipliers lambda i)
    (hobjective_lower :
      ∀ x : Fin n → ℝ, x ∈ P.constraintSet → v ≤ P.kuhnTuckerObjective lambda x) :
    ∀ u : Fin m → ℝ, ∀ x : Fin n → ℝ,
      x ∈ (P.perturbedProblem u).feasibleSet →
        v ≤ P.objective x + ∑ i : Fin m, lambda i * u i := by
  intro u x hx
  have hkuhn_lower : v ≤ P.kuhnTuckerObjective lambda x := hobjective_lower x hx.1
  have hkuhn_upperE :
      ((P.kuhnTuckerObjective lambda x : ℝ) : EReal) ≤
        (((P.objective x + ∑ i : Fin m, lambda i * u i) : ℝ) : EReal) :=
    BookOrdinaryConvexProgram.kuhnTuckerObjective_le_of_perturbedFeasible
      P lambda hx hlambda_nonneg
  have hkuhn_upper :
      P.kuhnTuckerObjective lambda x ≤ P.objective x + ∑ i : Fin m, lambda i * u i :=
    EReal.coe_le_coe_iff.1 hkuhn_upperE
  -- Combine the ambient lower bound with the perturbed-feasibility upper estimate.
  exact le_trans hkuhn_lower hkuhn_upper

/-- Assume that the optimal value `p(0)` of `(P)` is finite, where
`p = P.perturbationFunction`. Let `lambda ∈ ℝ^m`. Then the following are equivalent:

1. `lambda` is a Kuhn--Tucker vector for `(P)`.
2. For every `u ∈ ℝ^m`, one has
   `p(u) + ∑ i, lambda i * u i ≥ p(0)`. -/
theorem isKuhnTuckerVector_iff_perturbation_support
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ)
    (hp0_finite : ∃ p0 : ℝ, P.perturbationFunction 0 = (p0 : EReal)) :
    P.IsKuhnTuckerVector lambda ↔
      ∀ u : Fin m → ℝ,
        P.perturbationFunction u + (((∑ i : Fin m, lambda i * u i) : ℝ) : EReal) ≥
          P.perturbationFunction 0 := by
  rcases hp0_finite with ⟨p0, hp0⟩
  constructor
  · intro hKT
    rcases hKT with ⟨hlambda_nonneg, v, hv, hopt⟩
    have hp0_eq_v : P.perturbationFunction 0 = (v : EReal) :=
      (perturbationFunction_zero P).trans hopt
    have hobjective_lower :
        ∀ x : Fin n → ℝ, x ∈ P.constraintSet → v ≤ P.kuhnTuckerObjective lambda x := by
      intro x hx
      apply EReal.coe_le_coe_iff.mp
      rw [← hv]
      exact sInf_le ⟨x, hx, rfl⟩
    exact perturbationSupport_of_perturbedFeasible_lowerBound P lambda hp0_eq_v
      (perturbedFeasible_lowerBound_of_kuhnTucker P lambda hlambda_nonneg hobjective_lower)
  · intro hbound
    -- Test the supporting inequality on single-coordinate relaxations to recover the sign
    -- condition on the inequality multipliers.
    have hlambda_nonneg : ∀ i : Fin r, 0 ≤ P.inequalityMultipliers lambda i := by
      intro i
      let u : Fin m → ℝ :=
        fun k ↦ if k = Fin.castLE P.inequalityCount_le_constraintCount i then 1 else 0
      have hrelax : P.perturbationFunction u ≤ P.perturbationFunction 0 :=
        perturbation_le_zero_of_singleRelaxation
          P i 1 (by norm_num)
      have hbound_u :
          P.perturbationFunction 0 ≤
            P.perturbationFunction u + ((P.inequalityMultipliers lambda i : ℝ) : EReal) := by
        have hsum : (∑ k : Fin m, lambda k * u k) = P.inequalityMultipliers lambda i := by
          dsimp [u]
          simpa using sum_mul_singleInequality P lambda i 1
        simpa [hsum] using hbound u
      have hupper_u :
          P.perturbationFunction u + ((P.inequalityMultipliers lambda i : ℝ) : EReal) ≤
            P.perturbationFunction 0 + ((P.inequalityMultipliers lambda i : ℝ) : EReal) := by
        simpa [add_comm, add_left_comm, add_assoc] using
          (show P.perturbationFunction u + ((P.inequalityMultipliers lambda i : ℝ) : EReal) ≤
              P.perturbationFunction 0 + ((P.inequalityMultipliers lambda i : ℝ) : EReal) from by
            simpa [add_comm, add_left_comm, add_assoc] using
              add_le_add_right hrelax ((P.inequalityMultipliers lambda i : ℝ) : EReal))
      have hreal : p0 ≤ p0 + P.inequalityMultipliers lambda i := by
        have hereal : ((p0 : ℝ) : EReal) ≤ ((p0 + P.inequalityMultipliers lambda i : ℝ) : EReal) := by
          calc
            ((p0 : ℝ) : EReal) = P.perturbationFunction 0 := hp0.symm
            _ ≤ P.perturbationFunction u + ((P.inequalityMultipliers lambda i : ℝ) : EReal) :=
              hbound_u
            _ ≤ P.perturbationFunction 0 + ((P.inequalityMultipliers lambda i : ℝ) : EReal) :=
              hupper_u
            _ = ((p0 + P.inequalityMultipliers lambda i : ℝ) : EReal) := by
              rw [hp0]
              simpa using (EReal.coe_add p0 (P.inequalityMultipliers lambda i)).symm
        exact_mod_cast hereal
      linarith
    -- The global lower support now yields a lower bound on the Kuhn--Tucker objective over `C`.
    have hsinf_lower :
        P.perturbationFunction 0 ≤
          sInf ((fun x ↦ ((P.kuhnTuckerObjective lambda x : ℝ) : EReal)) '' P.constraintSet) := by
      refine le_sInf ?_
      rintro _ ⟨x, hx, rfl⟩
      exact
        le_kuhnTuckerObjective_of_perturbation_support
          P lambda hbound hx
    -- Compare the Kuhn--Tucker infimum with the primal optimal value using feasible points.
    have hsinf_upper :
        sInf ((fun x ↦ ((P.kuhnTuckerObjective lambda x : ℝ) : EReal)) '' P.constraintSet) ≤
          P.optimalValue := by
      rw [BookOrdinaryConvexProgram.optimalValue]
      refine le_sInf ?_
      rintro _ ⟨x, hxFeas, rfl⟩
      have hsinf_le_x :
          sInf ((fun y ↦ ((P.kuhnTuckerObjective lambda y : ℝ) : EReal)) '' P.constraintSet) ≤
            ((P.kuhnTuckerObjective lambda x : ℝ) : EReal) := by
        exact sInf_le ⟨x, hxFeas.1, rfl⟩
      have hkuhn_le_obj :
          ((P.kuhnTuckerObjective lambda x : ℝ) : EReal) ≤ ((P.objective x : ℝ) : EReal) := by
        have hxZero : x ∈ (P.perturbedProblem 0).feasibleSet := by
          obtain ⟨hxC, hineq, heq⟩ := hxFeas
          exact (P.mem_perturbedFeasibleSet_iff 0 x).2 ⟨hxC,
            by simpa [inequalityMultipliers] using hineq,
            by simpa [equalityMultipliers] using heq⟩
        simpa using P.kuhnTuckerObjective_le_of_perturbedFeasible lambda hxZero hlambda_nonneg
      exact le_trans hsinf_le_x hkuhn_le_obj
    have hsinf_eq_p0 :
        sInf ((fun x ↦ ((P.kuhnTuckerObjective lambda x : ℝ) : EReal)) '' P.constraintSet) =
          (p0 : EReal) := by
      apply le_antisymm
      · calc
          sInf ((fun x ↦ ((P.kuhnTuckerObjective lambda x : ℝ) : EReal)) '' P.constraintSet) ≤
              P.optimalValue := hsinf_upper
          _ = P.perturbationFunction 0 :=
            (perturbationFunction_zero P).symm
          _ = (p0 : EReal) := hp0
      · simpa [hp0] using hsinf_lower
    exact
      ⟨hlambda_nonneg, p0, hsinf_eq_p0,
        by
          simpa [hp0] using
            (perturbationFunction_zero P).symm⟩

/-- The inequality-constraint indices for which the constraint function is not affine on the
ambient constraint set. -/
@[expose] def nonaffineInequalityIndices {n m r : ℕ}
    (P : BookOrdinaryConvexProgram n m r) : Set (Fin r) :=
  {i | ¬ AffineOnSet (Fin n → ℝ) P.constraintSet (P.inequalityConstraint i)}

/-- A relative-interior feasible point is strict on the nonaffine inequality indices when every
inequality constraint in `P.nonaffineInequalityIndices` is satisfied with strict inequality at
that point. -/
@[expose] def HasStrictFeasiblePointOnNonaffineInequalityIndices
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) : Prop :=
  ∃ x : Fin n → ℝ,
    x ∈ euclideanRelativeInterior_fin n P.constraintSet ∧
      x ∈ P.feasibleSet ∧
        ∀ i ∈ P.nonaffineInequalityIndices, P.inequalityConstraint i x < 0

/-- A strict feasible point makes the perturbation value at `0`
finite from above. -/
lemma perturbationFunction_zero_ne_top
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r)
    (hstrict_feasible : P.HasStrictFeasiblePointOnNonaffineInequalityIndices) :
    P.perturbationFunction 0 ≠ (⊤ : EReal) := by
  rcases hstrict_feasible with ⟨x, _hxri, hxFeasible, _⟩
  -- A feasible point of `P` is also feasible for the zero perturbation, so `p(0)` is bounded
  -- above by a real objective value.
  have hle :
      P.perturbationFunction 0 ≤ ((P.objective x : ℝ) : EReal) := by
    rw [perturbationFunction_zero P,
      BookOrdinaryConvexProgram.optimalValue]
    exact sInf_le ⟨x, hxFeasible, rfl⟩
  intro hp0_top
  rw [hp0_top] at hle
  simp at hle

/-- When the optimal value is not bottom and strict feasibility on the
nonaffine inequality constraints, the perturbation value at `0` is an actual real number. -/
lemma exists_real_perturbationFunction_zero
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r)
    (hoptimal_ne_bot : P.optimalValue ≠ (⊥ : EReal))
    (hstrict_feasible : P.HasStrictFeasiblePointOnNonaffineInequalityIndices) :
    ∃ p0 : ℝ, P.perturbationFunction 0 = (p0 : EReal) := by
  have hp0_ne_top : P.perturbationFunction 0 ≠ (⊤ : EReal) :=
    perturbationFunction_zero_ne_top P hstrict_feasible
  have hp0_ne_bot : P.perturbationFunction 0 ≠ (⊥ : EReal) := by
    simpa [perturbationFunction_zero P] using hoptimal_ne_bot
  refine ⟨(P.perturbationFunction 0).toReal, ?_⟩
  simpa using (EReal.coe_toReal (x := P.perturbationFunction 0) hp0_ne_top hp0_ne_bot).symm

/-- The strict-feasible witness already separates the inequality
block into a strict nonaffine part and a weak affine part, while satisfying the equality block
exactly. -/
lemma exists_feasible_split_of_strict_nonaffine
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r)
    (hstrict_feasible : P.HasStrictFeasiblePointOnNonaffineInequalityIndices) :
    ∃ x : Fin n → ℝ,
      x ∈ P.constraintSet ∧
        (∀ i ∈ P.nonaffineInequalityIndices, P.inequalityConstraint i x < 0) ∧
          (∀ i : Fin r, P.inequalityConstraint i x ≤ 0) ∧
            (∀ j : Fin (m - r), P.equalityConstraint j x = 0) := by
  rcases hstrict_feasible with ⟨x, _hxri, hxFeasible, hstrict⟩
  rcases hxFeasible with ⟨hxC, hineq, heq⟩
  exact ⟨x, hxC, hstrict, hineq, heq⟩

/-- Once the optimal value is the finite real `v`, no feasible point
can have objective value strictly below `v`. -/
lemma not_exists_feasible_objective_lt_optimalValue
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) {v : ℝ}
    (hoptimal : P.optimalValue = (v : EReal)) :
    ¬ ∃ x : Fin n → ℝ, x ∈ P.feasibleSet ∧ P.objective x < v := by
  intro hlt
  rcases hlt with ⟨x, hxFeasible, hxlt⟩
  -- Any feasible point contributes an upper bound to the infimum defining `P.optimalValue`.
  have hopt_le_obj :
      P.optimalValue ≤ ((P.objective x : ℝ) : EReal) := by
    rw [BookOrdinaryConvexProgram.optimalValue]
    exact sInf_le ⟨x, hxFeasible, rfl⟩
  have hv_le_obj : (v : EReal) ≤ ((P.objective x : ℝ) : EReal) := by
    simpa [hoptimal] using hopt_le_obj
  have hv_le_obj_real : v ≤ P.objective x :=
    EReal.coe_le_coe_iff.1 hv_le_obj
  linarith

/-- Finiteness of `p(0)` already places the origin in the effective
domain of the perturbation function. -/
lemma zero_mem_perturbationDomain_of_finite
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r)
    (hpFinite : P.perturbationFunction 0 ≠ (⊤ : EReal) ∧
      P.perturbationFunction 0 ≠ (⊥ : EReal)) :
    (0 : Fin m → ℝ) ∈
      effectiveDomain (Set.univ : Set (Fin m → ℝ)) P.perturbationFunction := by
  -- Effective-domain membership on `Set.univ` only asks that the value at the point is not `⊤`.
  rw [effectiveDomain_eq]
  exact ⟨by simp, lt_top_iff_ne_top.mpr hpFinite.1⟩

/-- All constraint functions of `P` are affine on the ambient space `ℝ^n`. -/
@[expose] def HasAffineConstraintFunctions {n m r : ℕ}
    (P : BookOrdinaryConvexProgram n m r) : Prop :=
  (∀ i : Fin r, AffineOnSet (Fin n → ℝ) Set.univ (P.inequalityConstraint i)) ∧
  ∀ i : Fin (m - r), AffineOnSet (Fin n → ℝ) Set.univ (P.equalityConstraint i)

/-- A supporting slope of the perturbation function at a real value at zero gives a
Kuhn–Tucker multiplier after negation. -/
lemma isKuhnTuckerVector_neg_of_mem_perturbationSlopes
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (g : Fin m → ℝ)
    (hp0_finite : ∃ p0 : ℝ, P.perturbationFunction 0 = (p0 : EReal))
    (hg : g ∈ ((dotProductEquiv ℝ (Fin m)) ⁻¹' subgradientInequalitySet P.perturbationFunction 0)) :
    P.IsKuhnTuckerVector (-g) := by
  -- Negating the Euclidean subgradient matches the sign convention used in the perturbation
  -- supporting inequality.
  have hsupport :
      ∀ u : Fin m → ℝ,
        P.perturbationFunction u + (((∑ i : Fin m, (-g) i * u i : ℝ)) : EReal) ≥
          P.perturbationFunction 0 :=
    by
      -- Avoid embedding proofs into terms: name the negated-subgradient membership first.
      have hnegmem :
          -(-g) ∈ ((dotProductEquiv ℝ (Fin m)) ⁻¹'
            subgradientInequalitySet P.perturbationFunction 0) := by
        simpa using hg
      exact
        (ERealFunction.neg_mem_supportingSlopesAtZero_iff
          P.perturbationFunction (-g)).1 hnegmem
  -- Theorem 6.28.2 turns that global affine lower support into the Kuhn--Tucker conditions.
  exact
    (BookOrdinaryConvexProgram.isKuhnTuckerVector_iff_perturbation_support P (-g) hp0_finite).2 hsupport

/-- A supporting slope at a real perturbation value at zero yields a Kuhn–Tucker vector. -/
lemma exists_kuhnTucker_of_perturbationSlopes_nonempty
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r)
    (hp0_finite : ∃ p0 : ℝ, P.perturbationFunction 0 = (p0 : EReal))
    (hsub : Set.Nonempty
      ((dotProductEquiv ℝ (Fin m)) ⁻¹' subgradientInequalitySet P.perturbationFunction 0)) :
    ∃ lambda : Fin m → ℝ, P.IsKuhnTuckerVector lambda := by
  rcases hsub with ⟨g, hg⟩
  -- The previous lemma converts the chosen perturbation subgradient into a Kuhn--Tucker vector
  -- after the textbook sign change `lambda = -g`.
  exact ⟨-g,
    isKuhnTuckerVector_neg_of_mem_perturbationSlopes
      P g hp0_finite hg⟩

/-- A strict feasible point on the nonaffine inequality indices witnesses nonemptiness
of the ambient constraint set. -/
theorem constraintSet_nonempty_of_strict_nonaffine
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r)
    (hstrict_feasible : P.HasStrictFeasiblePointOnNonaffineInequalityIndices) :
    P.constraintSet.Nonempty := by
  -- Unpack the strict-feasible witness and keep only the ambient-constraint membership.
  rcases hstrict_feasible with ⟨x0, _hx0ri, hx0Feasible, _⟩
  rcases hx0Feasible with ⟨hx0C, _, _⟩
  exact ⟨x0, hx0C⟩

end BookOrdinaryConvexProgram
