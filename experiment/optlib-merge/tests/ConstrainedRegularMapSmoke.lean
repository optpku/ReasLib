import «experiment».«optlib-merge».tests.ConstrainedRegularMapRecovery
open OptlibRecovery.Constrained Constrained_OptimizationProblem Matrix Filter Set
open scoped Topology
noncomputable section
-- The block statement applies to arbitrary matrices; it needs neither LICQ nor gradient rows.
example {n : ℕ} (p : Constrained_OptimizationProblem (EuclideanSpace ℝ (Fin n)) ∅ ∅)
    (x z : EuclideanSpace ℝ (Fin n))
    (hz : (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ z.ofLp = 0) : z = 0 := by
  have hdim : n - 0 = n := Nat.sub_zero n
  exact LICQ_injM (p := p) (x := x) z 0 1 0
    (by simp [active_set]) (Nat.zero_le _) (by simp) (by simp) (by simp)
    ⟨by simp, by simpa using hz⟩
-- The supplied implicit theorem allows m>n; no active-cardinality equation is required.
example (p : Constrained_OptimizationProblem (EuclideanSpace ℝ (Fin 0)) ∅ ∅)
    (x v : EuclideanSpace ℝ (Fin 0)) :
    ∃ (N : ℕ) (d : ℕ → EuclideanSpace ℝ (Fin 0)),
      (∀ k ≥ N, (0 : EuclideanSpace ℝ (p.active_set x) × (Fin (0 - 1) → ℝ)) = 0) ∧
        Tendsto d atTop (𝓝 x) := by
  have hempty : p.active_set x = ∅ := by simp [active_set]
  haveI : IsEmpty (p.active_set x) := by rw [hempty]; infer_instance
  have hr : LinearMap.range (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ]
      EuclideanSpace ℝ (p.active_set x) × (Fin (0 - 1) → ℝ)).toLinearMap = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    refine ⟨0, ?_⟩
    apply Prod.ext
    · apply WithLp.ofLp_injective
      ext i
      exact isEmptyElim i
    · ext i
      exact Fin.elim0 i
  exact LICQ_implicit_f (p := p) (m := 1) (Mx := 0) (Rz := fun _ => 0)
    (Rt := fun _ => 0) v (by simp) rfl (hasStrictFDerivAt_const 0 x) hr
-- Finite-dimensional kernel construction also works in zero dimension with no active rows.
example (p : Constrained_OptimizationProblem (EuclideanSpace ℝ (Fin 0)) ∅ ∅)
    (x : EuclideanSpace ℝ (Fin 0)) :
    ∃ Z : Matrix (Fin 0) (Fin (0 - 0)) ℝ,
      (0 : Matrix (p.active_set x) (Fin 0) ℝ) * Z = 0 ∧ Z.rank = 0 - 0 := by
  have hempty : p.active_set x = ∅ := by simp [active_set]
  haveI : IsEmpty (p.active_set x) := by rw [hempty]; infer_instance
  have hLI : p.LICQ x := linearIndependent_empty_type
  apply LICQ_existZ x hLI (by simp [active_set])
  ext i j
  exact isEmptyElim i
