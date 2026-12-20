/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.IndexedConstraintProblem.EuclideanKKT
public import ReasLib.Optimization.Constraints.LFCQ
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Linear constraint qualification

At a feasible point, linearity of the active constraints makes their
linearizations exact along rays. If the inactive inequalities are continuous
there, their positive slack keeps them feasible for sufficiently small steps.
Thus every nonzero linearized feasible direction gives a short feasible ray,
and the positive tangent cone equals the linearized cone. This is Abadie's
constraint qualification.

For a feasible local minimizer in real coordinate space with differentiable
objective and constraints, linearity of the active constraints therefore
gives a Karush–Kuhn–Tucker multiplier.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 8.2.
-/

@[expose] public noncomputable section
namespace ReasLib.IndexedConstraintProblem
variable {ι X : Type*} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {E I : Set ι}
/-- under `ConstraintQualification.LfcqAt problem.constraint (Optimization.Constraints.activeConstraintIndices E I problem.constraint) xStar`, every active constraint
of `problem` at `xStar` is differentiable. -/
theorem activeDifferentiable_of_lfcq
    (problem : IndexedConstraintProblem ι X E I) (xStar : X)
    (h_lfcq : ConstraintQualification.LfcqAt problem.constraint (Optimization.Constraints.activeConstraintIndices E I problem.constraint) xStar) :
    problem.HasDifferentiableActiveConstraintsAt xStar := by
  intro i hi
  -- Rewrite the active constraint to its linear representative and use differentiability of the
  -- associated continuous linear map.
  rcases h_lfcq i hi with ⟨ci, hci⟩
  let cci : X →L[ℝ] ℝ := ⟨ci, ci.continuous_of_finiteDimensional⟩
  simpa [hci, cci] using cci.differentiableAt

/-- along an active-constraint ray, LFCQ rewrites the
constraint value exactly as `t` times the linearized pairing. -/
theorem constraintOnRay_of_lfcq
    (problem : IndexedConstraintProblem ι X E I) (xStar d : X)
    (hxStar : xStar ∈ problem.toMinimizationProblem.feasibleSet)
    (h_lfcq : ConstraintQualification.LfcqAt problem.constraint (Optimization.Constraints.activeConstraintIndices E I problem.constraint) xStar) {i : ι}
    (hi : i ∈ Optimization.Constraints.activeConstraintIndices E I problem.constraint xStar) (t : ℝ) :
    problem.constraint i (xStar + t • d) = t * problem.linearizedConstraintPairing xStar d i := by
  -- Replace the active constraint with its linear representative and then normalize both sides.
  rcases h_lfcq i hi with ⟨ci, hci⟩
  have hx_zero : problem.constraint i xStar = 0 := by
    rcases (Optimization.Constraints.mem_activeConstraintIndices_iff E I problem.constraint xStar i).1 hi with hi_eq | hi_ineq
    · exact (problem.mem_feasibleSet_iff xStar).1 hxStar |>.1 i hi_eq
    · exact hi_ineq.2
  let cci : X →L[ℝ] ℝ := ⟨ci, ci.continuous_of_finiteDimensional⟩
  have hpair :
      problem.linearizedConstraintPairing xStar d i = ci d := by
    -- The Fréchet derivative of the linear representative is the representative itself.
    have hderiv :
        fderiv ℝ (problem.constraint i) xStar = cci := by
      rw [hci]
      simpa [cci] using cci.fderiv (x := xStar)
    simpa [problem.linearizedConstraintPairing_eq, cci] using
      congrArg (fun g : X →L[ℝ] ℝ ↦ g d) hderiv
  have hx_zero' : ci xStar = 0 := by
    simpa [hci] using hx_zero
  calc
    problem.constraint i (xStar + t • d)
        = ci (xStar + t • d) := by simpa [hci]
    _ = ci xStar + t * ci d := by simp
    _ = t * ci d := by rw [hx_zero', zero_add]
    _ = t * problem.linearizedConstraintPairing xStar d i := by rw [hpair]

/-- an inactive inequality remains nonnegative on a short
segment because it has strictly positive slack at `xStar` and is continuous there. -/
theorem inactiveNonnegOnSegment_of_continuousAt
    (problem : IndexedConstraintProblem ι X E I) (xStar d : X)
    (hxStar : xStar ∈ problem.toMinimizationProblem.feasibleSet)
    {i : ι} (h_cont : ContinuousAt (problem.constraint i) xStar)
    (hi : i ∈ I)
    (hi_not_active : i ∉ Optimization.Constraints.activeConstraintIndices E I problem.constraint xStar) :
    ∃ δi > 0, ∀ t ∈ Set.Icc (0 : ℝ) δi,
      0 ≤ problem.constraint i (xStar + t • d) := by
  have hpos : 0 < problem.constraint i xStar :=
    lt_of_le_of_ne ((problem.mem_feasibleSet_iff xStar).mp hxStar |>.2 i hi) (fun h ↦ hi_not_active ((Optimization.Constraints.mem_activeConstraintIndices_iff E I problem.constraint xStar i).mpr (Or.inr ⟨hi, h.symm⟩)))
  have hpos0 : 0 < (fun t : ℝ ↦ problem.constraint i (xStar + t • d)) 0 := by
    simpa using hpos
  have hcont :
      ContinuousAt (fun t : ℝ ↦ problem.constraint i (xStar + t • d)) 0 := by
    -- Compose continuity of the constraint at `xStar` with the affine ray `t ↦ xStar + t • d`.
    have hray : ContinuousAt (fun t : ℝ ↦ xStar + t • d) 0 := by
      change ContinuousAt ((fun t : ℝ ↦ xStar) + fun t : ℝ ↦ t • d) 0
      exact continuous_const.add (continuous_id.smul continuous_const) |>.continuousAt
    have hconstraint0 : ContinuousAt (problem.constraint i) ((fun t : ℝ ↦ xStar + t • d) 0) := by
      simpa using h_cont
    exact ContinuousAt.comp hconstraint0 hray
  have hpos_event :
      ∀ᶠ t in nhds (0 : ℝ), 0 < problem.constraint i (xStar + t • d) :=
    hcont (lt_mem_nhds hpos0)
  rcases Metric.mem_nhds_iff.mp hpos_event with ⟨ε, hε_pos, hε_ball⟩
  refine ⟨ε / 2, by positivity, ?_⟩
  intro t ht
  have ht_ball : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    have ht_lt : t < ε := by linarith [ht.2]
    simpa [abs_of_nonneg ht.1] using ht_lt
  exact (hε_ball ht_ball).le

/-- Specialization to differentiability of all constraints at the feasible point. -/
theorem inactiveNonnegOnSegment
    (problem : IndexedConstraintProblem ι X E I) (xStar d : X)
    (hxStar : xStar ∈ problem.toMinimizationProblem.feasibleSet)
    (h_constraints : problem.HasDifferentiableConstraintsAt xStar) {i : ι}
    (hi : i ∈ I)
    (hi_not_active : i ∉ Optimization.Constraints.activeConstraintIndices E I problem.constraint xStar) :
    ∃ δi > 0, ∀ t ∈ Set.Icc (0 : ℝ) δi,
      0 ≤ problem.constraint i (xStar + t • d) :=
  problem.inactiveNonnegOnSegment_of_continuousAt xStar d hxStar (h_constraints i).continuousAt hi hi_not_active

/-- every nonzero linearized feasible direction becomes a
source feasible direction under LFCQ. -/
theorem feasibleDirection_of_lfcq_of_continuousAt_inactive
    (problem : IndexedConstraintProblem ι X E I) (xStar d : X)
    (hxStar : xStar ∈ problem.toMinimizationProblem.feasibleSet)
    (h_cont : ∀ i ∈ I, i ∉ Optimization.Constraints.activeConstraintIndices E I problem.constraint xStar →
      ContinuousAt (problem.constraint i) xStar)
    (h_lfcq : ConstraintQualification.LfcqAt problem.constraint (Optimization.Constraints.activeConstraintIndices E I problem.constraint) xStar)
    (hd : d ∈ problem.linearizedFeasibleDirectionSet xStar) (hd_ne : d ≠ 0) :
    IsFeasibleDirectionAt problem.toMinimizationProblem.feasibleSet xStar d := by
  rw [problem.mem_linearizedFeasibleDirectionSet_iff_explicit] at hd
  rcases hd with ⟨_, _, h_eq, h_activeIneq⟩
  -- Build one short positive radius for each inactive inequality.
  classical
  have h_radius :
      ∀ i : ι,
        i ∈ I →
          i ∉ Optimization.Constraints.activeConstraintIndices E I problem.constraint xStar →
            ∃ δi > 0, ∀ t ∈ Set.Icc (0 : ℝ) δi,
              0 ≤ problem.constraint i (xStar + t • d) := by
    intro i hi hi_not_active
    exact problem.inactiveNonnegOnSegment_of_continuousAt xStar d hxStar (h_cont i hi hi_not_active) hi hi_not_active
  let radius : ι → ℝ := fun i ↦
    if h : i ∈ I ∧ i ∉ Optimization.Constraints.activeConstraintIndices E I problem.constraint xStar then
      Classical.choose (h_radius i h.1 h.2)
    else
      1
  have hradius_pos : ∀ i : ι, 0 < radius i := by
    intro i
    by_cases hi : i ∈ I ∧ i ∉ Optimization.Constraints.activeConstraintIndices E I problem.constraint xStar
    · simpa [radius, hi] using (Classical.choose_spec (h_radius i hi.1 hi.2)).1
    · simp [radius, hi]
  have hradius_mem :
      ∀ {i : ι}, i ∈ I →
        i ∉ Optimization.Constraints.activeConstraintIndices E I problem.constraint xStar →
          ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) (radius i) →
            0 ≤ problem.constraint i (xStar + t • d) := by
    intro i hi hi_not_active t ht
    have hi' : i ∈ I ∧ i ∉ Optimization.Constraints.activeConstraintIndices E I problem.constraint xStar :=
      ⟨hi, hi_not_active⟩
    have ht' : t ∈ Set.Icc (0 : ℝ) (Classical.choose (h_radius i hi hi_not_active)) := by
      simpa [radius, hi'] using ht
    exact (Classical.choose_spec (h_radius i hi hi_not_active)).2 t ht'
  let inactive : Finset (ι) :=
    Finset.univ.filter (fun i ↦ i ∈ I ∧
      i ∉ Optimization.Constraints.activeConstraintIndices E I problem.constraint xStar)
  let radii : Finset ℝ := insert 1 (inactive.image radius)
  let δ : ℝ := radii.min' (by simp [radii])
  have hδ_pos : 0 < δ := by
    -- The inserted radius `1` handles the degenerate case with no inactive inequalities.
    rw [show δ = radii.min' (by simp [radii]) by rfl, Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · norm_num
    · rcases Finset.mem_image.1 hy with ⟨i, hi_mem, rfl⟩
      exact hradius_pos i
  refine ⟨hd_ne, ⟨δ, hδ_pos, ?_⟩⟩
  intro t ht
  -- Check the equality and inequality constraints separately on the short feasible ray.
  rw [problem.mem_feasibleSet_iff]
  constructor
  · intro i hi_eq
    have hi_active :
        i ∈ Optimization.Constraints.activeConstraintIndices E I problem.constraint xStar :=
      (Optimization.Constraints.mem_activeConstraintIndices_iff E I problem.constraint xStar i).2 (Or.inl hi_eq)
    rw [problem.constraintOnRay_of_lfcq xStar d hxStar
      h_lfcq hi_active t, h_eq i hi_eq, mul_zero]
  · intro i hi_ineq
    by_cases hi_active : i ∈ Optimization.Constraints.activeConstraintIndices E I problem.constraint xStar
    · have hi_not_eq : i ∉ E := by
        have hdisj : Disjoint E I := problem.disjoint
        exact Set.disjoint_right.mp hdisj hi_ineq
      have hi_activeIneq : i ∈ problem.activeInequalityIndices xStar := by
        rcases (Optimization.Constraints.mem_activeConstraintIndices_iff E I problem.constraint xStar i).1 hi_active with hi_eq | hi'
        · exact False.elim (hi_not_eq hi_eq)
        · exact hi'
      rw [problem.constraintOnRay_of_lfcq xStar d hxStar
        h_lfcq hi_active t]
      exact mul_nonneg ht.1 (h_activeIneq i hi_activeIneq)
    · have hi_mem : i ∈ inactive := by
        exact Finset.mem_filter.2 ⟨Finset.mem_univ i, hi_ineq, hi_active⟩
      have hδ_le : δ ≤ radius i := by
        exact Finset.min'_le radii (radius i) <|
          Finset.mem_insert.2 <| Or.inr <|
            Finset.mem_image.2 ⟨i, hi_mem, rfl⟩
      exact hradius_mem hi_ineq hi_active ⟨ht.1, le_trans ht.2 hδ_le⟩

/-- Specialization to differentiability of all constraints at the feasible point. -/
theorem feasibleDirection_of_linearized_of_lfcq
    (problem : IndexedConstraintProblem ι X E I) (xStar d : X)
    (hxStar : xStar ∈ problem.toMinimizationProblem.feasibleSet)
    (h_constraints : problem.HasDifferentiableConstraintsAt xStar)
    (h_lfcq : ConstraintQualification.LfcqAt problem.constraint (Optimization.Constraints.activeConstraintIndices E I problem.constraint) xStar)
    (hd : d ∈ problem.linearizedFeasibleDirectionSet xStar) (hd_ne : d ≠ 0) :
    IsFeasibleDirectionAt problem.toMinimizationProblem.feasibleSet xStar d :=
  problem.feasibleDirection_of_lfcq_of_continuousAt_inactive xStar d hxStar
    (fun i _ _ => (h_constraints i).continuousAt) h_lfcq hd hd_ne

/-- Under linearity of the active constraints, the Chapter 8
constraint qualification `problem.AbadieCQAt xStar` holds at the feasible point
`xStar`, provided inactive inequalities are continuous at `xStar`. -/
theorem abadie_of_lfcq_of_continuousAt_inactive
    (problem : IndexedConstraintProblem ι X E I) (xStar : X)
    (hxStar : xStar ∈ problem.toMinimizationProblem.feasibleSet)
    (h_cont : ∀ i ∈ I, i ∉ Optimization.Constraints.activeConstraintIndices E I problem.constraint xStar →
      ContinuousAt (problem.constraint i) xStar)
    (h_lfcq : ConstraintQualification.LfcqAt problem.constraint (Optimization.Constraints.activeConstraintIndices E I problem.constraint) xStar) :
    problem.AbadieCQAt xStar := by
  change posTangentConeAt _ xStar = _
  ext d
  constructor
  · intro hd
    -- The forward inclusion is the existing Chapter 8 tangent-to-linearized bridge.
    exact problem.posTangentConeAt_subset_linearized xStar hxStar (problem.activeDifferentiable_of_lfcq xStar h_lfcq) hd
  · intro hd
    by_cases hd_zero : d = 0
    · subst d
      -- The zero direction is always in the positive tangent cone at a feasible base point.
      exact (mem_posTangentConeAt_iff_exists_seq_pos).2 <|
        ⟨fun _ ↦ (0 : X), fun k ↦ 1 / ((k : ℝ) + 1), by
            intro k
            positivity, by
            intro k
            simpa [smul_zero] using hxStar, by
            exact
              (tendsto_const_nhds :
                Filter.Tendsto (fun _ : ℕ ↦ (0 : X)) Filter.atTop (nhds (0 : X))), by
            exact
              (tendsto_one_div_add_atTop_nhds_zero_nat :
                Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop (nhds (0 : ℝ)))⟩
    · exact
        (problem.feasibleDirection_of_lfcq_of_continuousAt_inactive
          xStar d hxStar h_cont h_lfcq hd hd_zero).mem_posTangentConeAt

/-- Specialization to differentiability of all constraints at the feasible point. -/
theorem abadie_of_lfcq
    (problem : IndexedConstraintProblem ι X E I) (xStar : X)
    (hxStar : xStar ∈ problem.toMinimizationProblem.feasibleSet)
    (h_constraints : problem.HasDifferentiableConstraintsAt xStar)
    (h_lfcq : ConstraintQualification.LfcqAt problem.constraint (Optimization.Constraints.activeConstraintIndices E I problem.constraint) xStar) :
    problem.AbadieCQAt xStar :=
  problem.abadie_of_lfcq_of_continuousAt_inactive xStar hxStar
    (fun i _ _ => (h_constraints i).continuousAt) h_lfcq

/-- Linear active constraints imply existence of a KKT multiplier at a feasible local
minimizer when the objective and constraints are differentiable. -/
theorem exists_kkt_of_lfcq {n : ℕ} (P : IndexedConstraintProblem ι (Fin n → ℝ) E I)
    (x : Fin n → ℝ) (hx : x ∈ P.toMinimizationProblem.feasibleSet)
    (hmin : IsLocalMinOn P.objective P.toMinimizationProblem.feasibleSet x)
    (hf : DifferentiableAt ℝ P.objective x) (hc : P.HasDifferentiableConstraintsAt x)
    (hl : ConstraintQualification.LfcqAt P.constraint (Optimization.Constraints.activeConstraintIndices E I P.constraint) x) :
    ∃ lam : ι → ℝ, P.IsEuclideanKKTPoint (WithLp.toLp 2 x) lam :=
  P.exists_isEuclideanKKTPoint_of_isLocalMinOn_of_abadie x hx hmin hf hc
    (P.abadie_of_lfcq x hx hc hl)

end ReasLib.IndexedConstraintProblem
