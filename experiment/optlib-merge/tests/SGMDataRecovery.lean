import experiment.«optlib-merge».tests.SubgradientViewDataRecovery
noncomputable section
namespace OptlibRecovery.SubgradientMethod
open OptlibRecovery.SubgradientView
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
class subgradient_method (f:E→ℝ) (x₀:E) where
  x:ℕ→E
  g:ℕ→E
  a:ℕ→ℝ
  ha:∀n,0<a n
  G:NNReal
  lipschitz:LipschitzWith G f
  initial:x 0=x₀
  update:∀k,x (k+1)=x k-a k • g k
  hg:∀n,g n∈SubderivAt f (x n)
end OptlibRecovery.SubgradientMethod
