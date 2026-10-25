import «experiment».«optlib-merge».tests.WeakDualityRecovery
-- Source and public boundary consumers for the full weak-duality integration.
open Set Matrix
open scoped BigOperators
namespace OptlibRecovery.Constrained
open Constrained_OptimizationProblem
noncomputable section

def emptyDomainDualProblem : Constrained_OptimizationProblem ℝ ∅ ∅ :=
  ⟨∅, fun _ _ => 0, fun _ _ => 0, by simp, fun x => x⟩
example (l : (∅ : Finset ℕ) → ℝ) (m : (∅ : Finset ℕ) → ℝ) :
    emptyDomainDualProblem.dual_objective l m = ⊤ := by
  exact dual_objective_eq_top_empty rfl l m
example (z : ((∅ : Finset ℕ) → ℝ) × ((∅ : Finset ℕ) → ℝ)) :
    z ∈ emptyDomainDualProblem.dual_problem.domain := by
  change emptyDomainDualProblem.dual_objective z.1 z.2 ≠ ⊥
  rw [dual_objective_eq_top_empty (p := emptyDomainDualProblem) rfl]
  exact top_ne_bot
example (z : ((∅ : Finset ℕ) → ℝ) × ((∅ : Finset ℕ) → ℝ)) :
    emptyDomainDualProblem.dual_problem.objective z = 0 := by
  change (emptyDomainDualProblem.dual_objective z.1 z.2).toReal = 0
  rw [dual_objective_eq_top_empty (p := emptyDomainDualProblem) rfl]
  rfl
example : emptyDomainDualProblem.inf_value = ⊤ := empty_domain_inf_value_top rfl

-- Actual complementary multipliers allow inactive constraints to be nonzero.
example : lagrangian_dual_objective (Set.univ : Set ℝ) (fun _ => (0 : ℝ))
    (fun _ => WithLp.toLp 2 (fun _ : Fin 1 => (-1 : ℝ)))
    (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
  apply lagrangian_dual_objective_eq_of_isMinOn_of_penalty_eq_zero
    (x := (0 : ℝ)) (by trivial)
  · intro y hy
    simp [lagrangian]
  · simp

end
end OptlibRecovery.Constrained

-- No completeness or finite-dimensional instance enters pointwise differentiability.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {τ σ : Finset ℕ}
    (p : OptlibRecovery.Constrained.Constrained_OptimizationProblem E τ σ)
    (hτ : τ = ∅) (x : E) (hf : DifferentiableAt ℝ p.objective x)
    (hg : ∀ i ∈ σ, DifferentiableAt ℝ (p.inequality_constraints i) x)
    (l : τ → ℝ) (m : σ → ℝ) :
    DifferentiableAt ℝ (fun y => p.Lagrange_function y l m) x :=
  OptlibRecovery.Constrained.diff_problem_diff_Lagrange hτ x hf hg l m

-- The empty sum still needs convexity of its domain, with no module structure on E.
example {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [IsOrderedRing 𝕜]
    {d : Set E} (hd : Convex 𝕜 d) :
    ConcaveOn 𝕜 d (fun _ : E => (0 : 𝕜)) := by
  simpa using (ConcaveOn.finset_sum (𝕜 := 𝕜) (∅ : Finset Unit)
    (fun (_ : Unit) (_ : E) => (0 : 𝕜)) hd (by simp))

-- Weak duality does not need a point or any vector-space structure on E.
example {E : Type*} [IsEmpty E] {m : ℕ} (f : E → ℝ)
    (g : E → EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin m)) :
    lagrangian_dual_objective Set.univ f g mu ≤
      sInf ((fun y : E => (f y : EReal)) '' Set.univ) := by
  exact lagrangian_dual_objective_le_sInf_of_penalty_nonpos mu
    Set.Subset.rfl (fun y _ => isEmptyElim y)

example : (OptlibRecovery.Constrained.emptyDomainDualProblem.dual_problem).sup_value = 0 := by
  simp [OptlibRecovery.Constrained.Constrained_OptimizationProblem.sup_value,
    OptlibRecovery.Constrained.Constrained_OptimizationProblem.dual_problem,
    OptlibRecovery.Constrained.Constrained_OptimizationProblem.dual_objective,
    OptlibRecovery.Constrained.emptyDomainDualProblem,
    OptlibRecovery.Constrained.Constrained_OptimizationProblem.FeasSet,
    OptlibRecovery.Constrained.Constrained_OptimizationProblem.FeasPoint]

-- A discrete primal type and a negative multiplier are allowed when total penalty is nonpositive.
example (f : Bool → ℝ) :
    lagrangian_dual_objective Set.univ f
      (fun _ => WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)))
      (WithLp.toLp 2 (fun _ : Fin 1 => (-1 : ℝ))) ≤
      sInf ((fun y : Bool => (f y : EReal)) '' Set.univ) := by
  apply lagrangian_dual_objective_le_sInf_of_penalty_nonpos
    (f := f) _ Set.Subset.rfl
  intro y hy
  norm_num [dotProduct, Fin.sum_univ_one]
