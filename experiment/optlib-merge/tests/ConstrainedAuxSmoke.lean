import «experiment».«optlib-merge».tests.ConstrainedAuxRecovery
open OptlibRecovery.Constrained
open Constrained_OptimizationProblem InnerProductSpace Filter Set
open scoped Topology BigOperators
noncomputable section
-- A norm-small image under a bijective linear map forces the original sequence to zero.
example {n m : ℕ} {τ σ : Finset ℕ}
    {p : Constrained_OptimizationProblem (EuclideanSpace ℝ (Fin n)) τ σ}
    (Mx : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (p.active_set 0) × (Fin (n - m) → ℝ))
    (v : EuclideanSpace ℝ (Fin n)) (hv : v ≠ 0) (hMx : Function.Bijective Mx)
    (u : ℕ → EuclideanSpace ℝ (Fin n))
    (hu : Tendsto (fun k => ‖Mx (u k)‖) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) :=
  (show Tendsto u atTop (comap (fun z => ‖Mx z‖) (𝓝 0)) from
    tendsto_comap_iff.mpr hu).mono_right (comap1 v hv hMx)
-- No LICQ is needed when the precise source CQ equality is supplied.
example {n : ℕ} {τ σ : Finset ℕ}
    {p : Constrained_OptimizationProblem (EuclideanSpace ℝ (Fin n)) τ σ}
    (x : EuclideanSpace ℝ (Fin n)) (hx : p.Local_Minimum x)
    (hf : Differentiable ℝ p.objective)
    (hCQ : p.linearized_feasible_directions x = legacyPosTangentConeAt p.FeasSet x)
    (v : EuclideanSpace ℝ (Fin n)) (hv : v ∈ p.linearized_feasible_directions x) :
    0 ≤ inner ℝ (gradient p.objective x) v := by
  exact le_of_not_gt (fun h => local_Minimum_constraint_qualification_descent_direction'
    x hx hf hCQ ⟨v, hv, h⟩)
-- Empty support is allowed, including zero-dimensional target space.
example (f : ({0} : Finset ℕ) → EuclideanSpace ℝ (Fin 0))
    (h : ∀ i, f i = 0) : ∑ i, f i = 0 := by
  simpa using subtype_sum ({0} : Finset ℕ) ∅ f (fun _ => 0)
    (fun i => by simpa using (h ⟨i.1, (Finset.mem_inter.mp i.2).1⟩).symm)
    (fun i _ => h i)
-- A nonzero affine constant is retained even when it makes the constraint infeasible.
private def constantProblem : Constrained_OptimizationProblem
    (EuclideanSpace ℝ (Fin 1)) {0} ∅ where
  domain := univ
  equality_constraints := fun _ _ => 3
  inequality_constraints := fun _ _ => 1
  eq_ine_not_intersect := by simp
  objective := fun _ => 0
private theorem constantLinearCQ (x : EuclideanSpace ℝ (Fin 1)) :
    constantProblem.LinearCQ x := by
  constructor
  · intro i hi
    exact ⟨0, 3, by ext z; simp [constantProblem]⟩
  · intro i hi
    simp [constantProblem] at hi
example (x : EuclideanSpace ℝ (Fin 1)) :
    ∃ a b, ((fun _ : EuclideanSpace ℝ (Fin 1) => (3 : ℝ)) =
      fun y => inner ℝ a y + b) ∧
      gradient (fun _ : EuclideanSpace ℝ (Fin 1) => (3 : ℝ)) x = a := by
  simpa [constantProblem] using
    LinearCQ_linear_constraint_gradient_eq x (constantLinearCQ x) 0 (by simp)
-- The inactive inequality family may be empty; no spurious nonempty instance is introduced.
example (x : EuclideanSpace ℝ (Fin 1)) :
    ∀ i ∈ constantProblem.active_set x ∩ (∅ : Finset ℕ),
      ∃ a b, constantProblem.inequality_constraints i = (fun y => inner ℝ a y + b) ∧
        gradient (constantProblem.inequality_constraints i) x = a :=
  LinearCQ_linear_constraint_gradient_ineq x (constantLinearCQ x)
-- With no constraints the KKT recovery really reduces to zero objective gradient.
example {n : ℕ}
    (p : Constrained_OptimizationProblem (EuclideanSpace ℝ (Fin n)) ∅ ∅)
    (x : EuclideanSpace ℝ (Fin n)) (hx : p.Local_Minimum x)
    (hf : Differentiable ℝ p.objective)
    (hCQ : p.linearized_feasible_directions x = legacyPosTangentConeAt p.FeasSet x) :
    gradient p.objective x = 0 := by
  obtain ⟨_, lam, mu, hg, _, _⟩ := first_order_neccessary_general p x hx hf
    (by simp) (by simp) hCQ
  simpa [Lagrange_function] using hg
