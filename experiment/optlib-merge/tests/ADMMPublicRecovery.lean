import ReasLib.Optimization.Algorithms.ADMM.Convex
import «experiment».«optlib-merge».tests.ADMMConvergenceRecovery
noncomputable section
open Set InnerProductSpace Filter Topology
namespace OptlibRecovery.ADMMPublic
open OptlibRecovery.ADMMScheme OptlibRecovery.ADMMScheme.ADMM_Converge_Proof
variable {E₁ E₂ F : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {admm : OptlibRecovery.ADMMScheme.ADMM E₁ E₂ F}
variable {admm_kkt : Existance_of_kkt admm}

theorem isOrbit : _root_.ADMM.IsOrbit admm.f₁ admm.f₂ admm.A₁ admm.A₂ admm.b
    admm.ρ admm.τ admm.x₁ admm.x₂ admm.y := by
  refine ⟨?_,?_,admm.itey⟩
  · intro k u hu
    have h := admm.itex₁ k hu
    change Augmented_Lagrangian_Function E₁ E₂ F admm.toOptProblem admm.ρ
      (admm.x₁ (k+1),admm.x₂ k,admm.y k) ≤
      Augmented_Lagrangian_Function E₁ E₂ F admm.toOptProblem admm.ρ
      (u,admm.x₂ k,admm.y k) at h
    change augmentedLagrangian admm.f₁ (fun v => admm.A₁ v+admm.A₂ (admm.x₂ k)-admm.b)
      (toDualMap ℝ F (admm.y k)) admm.ρ (admm.x₁ (k+1)) ≤
      augmentedLagrangian admm.f₁ (fun v => admm.A₁ v+admm.A₂ (admm.x₂ k)-admm.b)
      (toDualMap ℝ F (admm.y k)) admm.ρ u
    dsimp only [Augmented_Lagrangian_Function,augmentedLagrangian] at h ⊢
    linarith
  · intro k u hu
    have h := admm.itex₂ k hu
    change Augmented_Lagrangian_Function E₁ E₂ F admm.toOptProblem admm.ρ
      (admm.x₁ (k+1),admm.x₂ (k+1),admm.y k) ≤
      Augmented_Lagrangian_Function E₁ E₂ F admm.toOptProblem admm.ρ
      (admm.x₁ (k+1),u,admm.y k) at h
    change augmentedLagrangian admm.f₂ (fun v => admm.A₁ (admm.x₁ (k+1))+admm.A₂ v-admm.b)
      (toDualMap ℝ F (admm.y k)) admm.ρ (admm.x₂ (k+1)) ≤
      augmentedLagrangian admm.f₂ (fun v => admm.A₁ (admm.x₁ (k+1))+admm.A₂ v-admm.b)
      (toDualMap ℝ F (admm.y k)) admm.ρ u
    dsimp only [Augmented_Lagrangian_Function,augmentedLagrangian] at h ⊢
    linarith

theorem kkt_iff (a₁ : E₁) (a₂ : E₂) (ell : F) :
    Convex_KKT a₁ a₂ ell admm.toOptProblem ↔
      _root_.ADMM.IsKKT admm.f₁ admm.f₂ admm.A₁ admm.A₂ admm.b a₁ a₂ (toDualMap ℝ F ell) := by
  exact convexKKT_iff E₁ E₂ F admm.toOptProblem a₁ a₂ ell

theorem potential_eq [Setting E₁ E₂ F admm admm_kkt] (n : ℕ) :
    Φ (admm:=admm) (admm_kkt:=admm_kkt) n =
      _root_.ADMM.potential admm.A₁ admm.A₂ admm.ρ admm.τ admm_kkt.x₁ admm_kkt.x₂ admm_kkt.y
        (admm.x₁ n) (admm.x₂ n) (admm.y n) := rfl

theorem potential_descent [Setting E₁ E₂ F admm admm_kkt] (n : ℕ+) :
    Φ (admm:=admm) (admm_kkt:=admm_kkt) n - Φ (admm:=admm) (admm_kkt:=admm_kkt) (n+1) ≥
      min admm.τ (1+admm.τ-admm.τ^2)*admm.ρ*‖admm.A₂ (admm.x₂ n-admm.x₂ (n+1))‖^2 +
      min 1 (1+1/admm.τ-admm.τ)*admm.ρ*
        ‖admm.A₁ (e₁ (admm:=admm) (admm_kkt:=admm_kkt) (n+1))+
          admm.A₂ (e₂ (admm:=admm) (admm_kkt:=admm_kkt) (n+1))‖^2 := by
  exact (isOrbit (admm:=admm)).potential_descent admm.cf₁ admm.cf₂ admm.hrho admm.htau
    admm_kkt.x₁ admm_kkt.x₂ admm_kkt.y
    ((kkt_iff (admm:=admm) admm_kkt.x₁ admm_kkt.x₂ admm_kkt.y).mp admm_kkt.h) n

theorem summable_residual_sq [Setting E₁ E₂ F admm admm_kkt] :
    Summable (fun n => ‖admm.A₁ (e₁ (admm:=admm) (admm_kkt:=admm_kkt) n) +
      admm.A₂ (e₂ (admm:=admm) (admm_kkt:=admm_kkt) n)‖^2) := by
  have hk := (kkt_iff (admm:=admm) admm_kkt.x₁ admm_kkt.x₂ admm_kkt.y).mp admm_kkt.h
  have hs := (isOrbit (admm:=admm)).summable_residual_sq admm.cf₁ admm.cf₂ admm.hrho admm.htau
    ⟨admm_kkt.x₁,admm_kkt.x₂,admm_kkt.y,hk⟩
  have he : ∀ n, admm.A₁ (admm.x₁ n)+admm.A₂ (admm.x₂ n)-admm.b =
      admm.A₁ (e₁ (admm:=admm) (admm_kkt:=admm_kkt) n)+
        admm.A₂ (e₂ (admm:=admm) (admm_kkt:=admm_kkt) n) := by
    intro n
    dsimp only [e₁,e₂]
    rw [map_sub,map_sub,←admm_kkt.h.eq]
    abel
  simpa only [he] using hs

theorem summable_second_image_step_sq [Setting E₁ E₂ F admm admm_kkt] :
    Summable (fun n => ‖admm.A₂ (admm.x₂ (n+1)-admm.x₂ n)‖^2) := by
  exact (isOrbit (admm:=admm)).summable_second_image_step_sq admm.cf₁ admm.cf₂ admm.hrho admm.htau
    ⟨admm_kkt.x₁,admm_kkt.x₂,admm_kkt.y,
      (kkt_iff (admm:=admm) admm_kkt.x₁ admm_kkt.x₂ admm_kkt.y).mp admm_kkt.h⟩

variable [Setting E₁ E₂ F admm admm_kkt]
variable (fullrank₁ : Function.Injective admm.A₁) (fullrank₂ : Function.Injective admm.A₂)

omit [Setting E₁ E₂ F admm admm_kkt] in
theorem convergence
    [Setting E₁ E₂ F admm (admm_kkt₁ fullrank₁ fullrank₂ (admm_kkt:=admm_kkt) (_s:=⟨⟩))] :
    ∃ a₁ a₂ ell, Convex_KKT a₁ a₂ ell admm.toOptProblem ∧
      Tendsto admm.x₁ atTop (𝓝 a₁) ∧ Tendsto admm.x₂ atTop (𝓝 a₂) ∧
        Tendsto admm.y atTop (𝓝 ell) := by
  obtain ⟨u,v,z,hk,ht⟩ := (isOrbit (admm:=admm)).exists_kkt_tendsto
    admm.cf₁ admm.cf₂ admm.hrho admm.htau
    ⟨admm_kkt.x₁,admm_kkt.x₂,admm_kkt.y,
      (kkt_iff (admm:=admm) admm_kkt.x₁ admm_kkt.x₂ admm_kkt.y).mp admm_kkt.h⟩ fullrank₁ fullrank₂
  exact ⟨u,v,z,(kkt_iff (admm:=admm) u v z).mpr hk,
    ht.fst_nhds,ht.snd_nhds.fst_nhds,ht.snd_nhds.snd_nhds⟩
end OptlibRecovery.ADMMPublic
