import «experiment».«optlib-merge».tests.ConstrainedLinearRecovery
noncomputable section
namespace OptlibRecovery.Constrained
open Set InnerProductSpace Constrained_OptimizationProblem Matrix

-- This source use works without any CompleteSpace instance.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x v : E) :
    ∃ r > (0 : ℝ), ∀ t ∈ Icc 0 r,
      ∀ i ∈ (∅ : Finset ℕ), 0 < (0 : ℝ) := by
  let p : Constrained_OptimizationProblem E ∅ ∅ :=
    ⟨univ, fun _ _ => 0, fun _ _ => 0, by simp, fun _ => 0⟩
  simpa [p, active_set] using inactive_constraint (p := p) x v
    (by simp [FeasSet, FeasPoint, p]) (by simp)

-- A closed common interval contains 0 and its positive right endpoint.
example : ∃ r > (0 : ℝ), ∀ t ∈ Icc 0 r, t ≤ 1 ∧ t ≤ 3 := by
  obtain ⟨r, hr, hall⟩ := exist_forall_forall_exist
    (fun i t => t ≤ (i : ℝ) + 1) {0, 2} (by simp)
    (fun i hi => ⟨(i : ℝ) + 1, by positivity, fun t ht => ht.2⟩)
  exact ⟨r, hr, fun t ht => ⟨by simpa using hall t ht 0 (by simp),
    by have h := hall t ht 2 (by simp); norm_num at h; exact h⟩⟩

-- Finite columns are enough; the row index may be infinite.
example (y : EuclideanSpace ℝ (Fin 1)) :
    (fun _ : ℕ => y 0) =
      ((toEuclideanLin (fun _ : ℕ => fun _ : Fin 1 => (1 : ℝ))) y).ofLp := by
  rw [← mulVec_eq_toEuclidean]
  funext i
  simp [mulVec, dotProduct]

-- Cardinal equality does not require positive dimensions.
example : (0 : Matrix (Fin 0) (Fin 0) ℝ).rank = 0 := by
  have h := (inj_iff_full_finrank (M := (0 : Matrix (Fin 0) (Fin 0) ℝ)) rfl).mpr
    (fun v hv => by ext i; exact Fin.elim0 i)
  simpa using h

example :
    (∀ v : Fin 0 → ℝ, (0 : Matrix (Fin 0) (Fin 0) ℝ)ᵀ *ᵥ v = 0 → v = 0) ↔
    (∀ v : Fin 0 → ℝ, (0 : Matrix (Fin 0) (Fin 0) ℝ) *ᵥ v = 0 → v = 0) :=
  inj_transpose_iff_inj_of_sq rfl
end OptlibRecovery.Constrained
