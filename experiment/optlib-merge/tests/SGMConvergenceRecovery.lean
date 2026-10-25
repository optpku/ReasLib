import ReasLib.Optimization.Algorithms.Subgradient.SubgradientMethodConvergence
import experiment.«optlib-merge».tests.SGMFiniteRecovery
noncomputable section
open Set Filter Topology
namespace OptlibRecovery.SubgradientMethod
open OptlibRecovery.SGMLipschitz
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f:E→ℝ} (xm x₀:E) {alg:subgradient_method f x₀}
lemma subgradient_method_diminishing_step_size (hm:IsMinOn f univ xm)
    (ha':Tendsto alg.a atTop (𝓝 0))
    (ha'':Tendsto (fun k:ℕ=>∑ i∈Finset.range (k+1),alg.a i) atTop atTop) :
    Tendsto (fun k=>sInf {f (alg.x i) | i∈Finset.range (k+1)}) atTop (𝓝 (f xm)) := by
  apply subgradient_best_value_tendsto (G:=alg.G) (fun i=>(alg.ha i).le)
    (fun i=>by simpa only [OptlibRecovery.SubgradientView.SubderivAt_eq] using alg.hg i) alg.update
    (fun i=>Lipschitz_to_bounded_subgradient alg.lipschitz (alg.hg i)) xm
    (fun i=>hm (mem_univ (alg.x i))) ha'
  exact (tendsto_add_atTop_iff_nat 1).mp ha''
end OptlibRecovery.SubgradientMethod
