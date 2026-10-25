import ReasLib.Optimization.Algorithms.ProximalGradient.Convergence
noncomputable section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {g : E → EReal} {L : NNReal}
namespace OptlibRecovery.PGExplicitRate
theorem old_geometric_contract
    (hf : is_l_smooth_on f univ L) {z : ℕ → E} {t u : ℕ → ℝ} {m T A ℓ : ℝ}
    (hm : 0 < m) (ht : ∀ n, m ≤ t n)
    (hupper : ∀ n, t n ≤ T) (hsmall : T*(L:ℝ) < 1) (hA : 0 < A)
    (hu : ∀ n, g (z n)+(f (z n):EReal) = (u n:EReal))
    (hlower : ∀ n, ℓ ≤ u n)
    (hKL : ∀ n, ℓ < u (n+1) →
      1 ≤ ENNReal.ofReal (A/(2*Real.sqrt (u (n+1)-ℓ)))*
        Metric.infEDist 0 (strongLimitingSubdifferential (fun v => g v+(f v:EReal)) (z (n+1))))
    (hp : ∀ n, z (n+1) ∈ prox[fun v => (t n:EReal)*g v]
      (z n-t n • gradient f (z n))) :
    ∃ μ, 0 < μ ∧
      let q := A^2*(m⁻¹+(L:ℝ))^2/(4*μ+A^2*(m⁻¹+(L:ℝ))^2)
      0 ≤ q ∧ q < 1 ∧ (∀ n, u n-ℓ ≤ (u 0-ℓ)*q^n) ∧
        ∃ p, Tendsto z atTop (𝓝 p) ∧
          ∀ n, ‖z n-p‖ ≤ Real.sqrt ((u 0-ℓ)/μ)*(Real.sqrt q)^n/(1-Real.sqrt q) := by
  have h := hf.proximal_gradient_geometric_rate_ereal hm ht hupper hsmall hA hu hlower hKL hp
  exact ⟨(1/T-(L:ℝ))/2,h⟩
end OptlibRecovery.PGExplicitRate
