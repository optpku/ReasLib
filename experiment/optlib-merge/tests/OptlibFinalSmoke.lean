import «experiment».«optlib-merge».tests.OptlibFinalRecovery
open Set
example {φ : ℝ → ℝ} {η L μ β : ℝ} {u a : ℕ → ℝ} {slope : ℕ → ENNReal}
    (hφ : IsKLDesingularizer φ η) (hμ : 0 < μ) (hβ : 0 ≤ β)
    (ha : ∀ n, 0 ≤ a n) (hband : ∀ n, u n-L ∈ Ioo 0 η)
    (hdescent : ∀ n, μ * a (n+1)^2 ≤ u n-u (n+1))
    (hslope : ∀ n, slope n ≤ ENNReal.ofReal (β*a n))
    (hKL : ∀ n, 1 ≤ ENNReal.ofReal (deriv φ (u n-L))*slope n) : Summable a :=
  hφ.summable_of_descent_of_slope_bound hμ hβ ha hband hdescent hslope hKL
