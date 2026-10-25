import ReasLib
import «experiment».«optlib-merge».tests.ADMMFoundationRecovery
-- Exact source data boundaries and mixed canonical consumers.
namespace OptlibRecovery.ADMMScheme.ADMM_Converge_Proof
noncomputable section
open Set InnerProductSpace
variable {E₁ E₂ F : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (admm : ADMM E₁ E₂ F) (p : Existance_of_kkt admm)

-- This empty Type class needs no additional mathematical hypotheses.
example : Nonempty (Setting E₁ E₂ F admm p) := ⟨{}⟩

example [Setting E₁ E₂ F admm p] :
    u (admm := admm) (admm_kkt := p) (1 : ℕ+) =
      -admm.A₁.adjoint (admm.y 1 + ((1 - admm.τ) * admm.ρ) •
        (admm.A₁ (admm.x₁ 1 - p.x₁) + admm.A₂ (admm.x₂ 1 - p.x₂)) +
        admm.ρ • admm.A₂ (admm.x₂ 0 - admm.x₂ 1)) := by
  simp [u, e₁, e₂]

example [Setting E₁ E₂ F admm p] :
    v (admm := admm) (admm_kkt := p) 0 =
      -admm.A₂.adjoint (admm.y 0 + ((1 - admm.τ) * admm.ρ) •
        (admm.A₁ (admm.x₁ 0 - p.x₁) + admm.A₂ (admm.x₂ 0 - p.x₂))) := rfl

example [Setting E₁ E₂ F admm p] :
    M (admm := admm) (admm_kkt := p) (1 : ℕ+) =
      ((1 - admm.τ) * admm.ρ) * inner ℝ
        (admm.A₂ (admm.x₂ 1 - admm.x₂ 0))
        (admm.A₁ (admm.x₁ 0) + admm.A₂ (admm.x₂ 0) - admm.b) := by
  simp [M, show (1 : ℕ+).natPred = 0 from rfl]

example : dualKKTConditions E₁ E₂ F admm.f₁ admm.f₂ admm.A₁ admm.A₂ admm.b
    p.x₁ p.x₂ (toDualMap ℝ F p.y) :=
  (convexKKT_iff E₁ E₂ F admm.toOptProblem p.x₁ p.x₂ p.y).mp p.h

end
end OptlibRecovery.ADMMScheme.ADMM_Converge_Proof

section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
-- The norm identity has no completeness or ADMM data requirement.
example (A : E →L[ℝ] F) (x y : E) : ‖A (x-y)‖ = ‖A (y-x)‖ :=
  OptlibRecovery.ADMMScheme.ADMM_Converge_Proof.norm_comm A x y
end
