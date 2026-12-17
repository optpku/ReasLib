/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.AugmentedLagrangian
public import ReasLib.Optimization.Constraints.MixedAugmentedLagrangian.Energy
public import ReasLib.Optimization.Algorithms.AugmentedLagrangian.PenaltyWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Convergence alternative for a mixed augmented Lagrangian method

A common additive bound on the subproblem errors suffices. Merely allowing
a different arbitrary error at every stage would not give this conclusion.
The tolerance here is fixed before the run is generated.

## References

* W. Sun and Y.-X. Yuan, *Optimization Theory and Methods: Nonlinear
  Programming*, §10.4, Algorithm 10.4.1 and Theorem 10.4.2.
-/

public section

noncomputable section

open Filter ReasLib.Optimization.Constraints.MixedConstraintProblem

namespace AugmentedLagrangianMethod

variable {n m : ℕ} (A : AugmentedLagrangianMethod n m)

private theorem no_stop (hn : ¬ A.finitelyTerminates) {k : ℕ} (hk : 1 ≤ k) :
    ¬ A.terminatedAt k := fun ht => hn ⟨k, hk, ht⟩

/-- The penalties are coordinatewise nondecreasing on an infinite run. -/
theorem penaltyParameter_mono_of_not_finitelyTerminates (hn : ¬ A.finitelyTerminates)
    {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (i : Fin m) :
    A.penaltyParameter j i ≤ A.penaltyParameter k i := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have ht := hj.trans hk
    apply ih.trans
    rw [A.penaltyParameter_update_eq ht (A.no_stop hn ht) i]
    split
    · exact le_rfl
    · exact le_max_of_le_left (by linarith [A.penaltyParameterPos k ht i])

/-- A uniform upper bound on the augmented objective minus the objective
at the trial points gives a linear bound on all weighted squared violations. -/
theorem exists_weighted_violation_bound (hn : ¬ A.finitelyTerminates)
    {D : ℝ} (hd : ∀ k, 1 ≤ k →
      A.stageObjective k (A.iterate (k + 1)) - A.objectiveValueAt (k + 1) ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ i : Fin m,
      A.penaltyParameter k i * |A.problem.constraintViolation (A.iterate (k + 1)) i| ^ 2 ≤
        C * k := by
  let E (k : ℕ) := multiplierEnergy (A.multiplier k) (A.penaltyParameter k)
  let L := max (E 1) (2 * D)
  have hL : 0 ≤ L := (multiplierEnergy_nonneg _ (A.penaltyParameterPos 1 le_rfl)).trans
    (le_max_left (E 1) _)
  have hD : 2 * D ≤ L := le_max_right _ _
  have hinc (k) (hk : 1 ≤ k) :
      multiplierEnergy (A.multiplier (k + 1)) (A.penaltyParameter k) ≤ E k + L := by
    rw [A.multiplier_update_eq hk (A.no_stop hn hk)]
    apply sub_le_iff_le_add'.mp
    unfold E
    rw [A.problem.multiplierEnergy_update _ (A.penaltyParameterPos k hk)]
    exact (mul_le_mul_of_nonneg_left (hd k hk) (by norm_num : (0 : ℝ) ≤ 2)).trans hD
  have hE (k) (hk : 1 ≤ k) : E k ≤ L * k := by
    induction k, hk using Nat.le_induction with
    | base => simpa using (show E 1 ≤ L from le_max_left _ _)
    | succ k hk ih =>
      apply (multiplierEnergy_antitone (A.multiplier (k + 1)) (A.penaltyParameterPos k hk)
        (A.penaltyParameter_mono_of_not_finitelyTerminates hn hk (Nat.le_succ k))).trans
      refine (hinc k hk).trans ?_
      rw [Nat.cast_succ, mul_add, mul_one]
      exact add_le_add_left ih _
  refine ⟨6 * L, by positivity, fun k hk i => ?_⟩
  have hw := A.problem.weighted_violation_sq_le_energy (A.multiplier k)
    (A.penaltyParameterPos k hk) (A.iterate (k + 1)) i
  rw [← A.multiplier_update_eq hk (A.no_stop hn hk)] at hw
  apply hw.trans
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he := hE k hk
  have hi := hinc k hk
  unfold E at he hi
  nlinarith only [he, hi, mul_le_mul_of_nonneg_left hkr hL]

/-- The violation is arbitrarily small arbitrarily late if the augmented
penalty contribution stays bounded above. This also covers tolerance zero. -/
theorem frequently_small_violation (hn : ¬ A.finitelyTerminates)
    {D : ℝ} (hd : ∀ k, 1 ≤ k →
      A.stageObjective k (A.iterate (k + 1)) - A.objectiveValueAt (k + 1) ≤ D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k : ℕ in atTop, A.problem.linftyConstraintViolation (A.iterate (k + 1)) ≤ ε := by
  obtain ⟨C, hC, hb⟩ := A.exists_weighted_violation_bound hn hd
  have hw := eventually_exists_small_penalty_residuals
    (fun k i => A.penaltyParameter k i)
    (fun k i => |A.problem.constraintViolation (A.iterate k) i|) hC hε
    (A.penaltyParameterPos 1 le_rfl) (fun _ _ => abs_nonneg _)
    (fun _ _ hj hjk => A.penaltyParameter_mono_of_not_finitelyTerminates hn hj hjk)
    (fun k hk i => by
      by_cases h : A.penaltyUpdateConditionAt k i
      · exact Or.inl h
      · right
        rw [A.penaltyParameter_update_of_not_condition hk (A.no_stop hn hk) i h]
        exact le_max_right _ _) hb
  refine frequently_atTop.mpr fun j => ?_
  obtain ⟨N, ⟨k, hk, _, hv⟩, hj⟩ := (hw.and (eventually_ge_atTop j)).exists
  refine ⟨k, by omega, ?_⟩
  rw [linftyConstraintViolation_eq, PiLp.norm_eq_ciSup]
  exact Real.iSup_le (fun i => by simpa [Real.norm_eq_abs] using hv i) hε.le

/-- The fixed positive tolerance is reached, or the objective liminf is
negative infinity. It suffices to know a common upper bound on the values
returned by the augmented subproblem solves. -/
theorem finite_or_unbounded_of_stage_bound (hε : 0 < A.tolerance)
    {U : ℝ} (hu : ∀ k, 1 ≤ k → A.stageObjective k (A.iterate (k + 1)) ≤ U) :
    A.finitelyTerminates ∨ A.objectiveFrequentlyBelowEveryReal := by
  refine or_iff_not_imp_left.mpr fun hn r => ?_
  by_contra h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (not_frequently.mp h)
  obtain ⟨b, hb⟩ := ((Set.finite_Iio N).image A.objectiveValueAt).bddBelow
  have hlo (k) : min b r ≤ A.objectiveValueAt k := by
    rcases lt_or_ge k N with hk | hk
    · exact (min_le_left _ _).trans (hb ⟨k, hk, rfl⟩)
    · exact (min_le_right _ _).trans (le_of_not_gt (hN k hk))
  have hf := A.frequently_small_violation hn
    (fun k hk => sub_le_sub (hu k hk) (hlo (k + 1))) hε
  obtain ⟨k, hk, ht⟩ := frequently_atTop.mp hf 1
  exact hn ⟨k, hk, ht⟩

/-- For a feasible problem, approximate global subproblem minimization with
a common additive error bound gives the convergence alternative for the
original positive tolerance of the run. -/
theorem finite_or_unbounded_of_uniform_subproblem_error
    (hε : 0 < A.tolerance) (hfeas : A.problem.feasibleSet.Nonempty)
    {η : ℝ} (herr : ∀ k, 1 ≤ k → ∀ y,
      A.stageObjective k (A.iterate (k + 1)) ≤ A.stageObjective k y + η) :
    A.finitelyTerminates ∨ A.objectiveFrequentlyBelowEveryReal := by
  obtain ⟨x, hx⟩ := hfeas
  refine A.finite_or_unbounded_of_stage_bound hε (U := A.problem.objective x + η)
    (fun k hk => (herr k hk x).trans ?_)
  exact add_le_add_left
    (A.problem.augmentedLagrangian_le_objective_of_mem _ (A.penaltyParameterPos k hk) hx) _

end AugmentedLagrangianMethod
