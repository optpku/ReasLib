import ReasLib.Optimization.Algorithms.Subgradient.SubgradientMethodConvergence
noncomputable section
open Set Filter Topology

-- Quadratic objectives need not be globally Lipschitz: only selected supports are bounded.
example (a:ℕ→ℝ) (ha:∀i,0≤a i) (ha0:Tendsto a atTop (𝓝 0))
    (hs:Tendsto (fun n=>∑ i∈Finset.range n,a i) atTop atTop) :
    Tendsto (fun k=>sInf {v:ℝ | ∃i∈Finset.range (k+1),(0:ℝ)^2=v}) atTop (𝓝 0) := by
  have h := subgradient_best_value_tendsto (f:=fun u:ℝ=>u^2) (x:=fun _=>0)
    (g:=fun _=>0) (G:=0) ha (fun i=>?_) (by simp) (by simp) 0 (by simp) ha0 hs
  · simpa using h
  · rw [mem_innerProductSubdifferentialAt_iff,←subdifferentialWithinAt_univ]
    intro y hy
    simpa using sq_nonneg y

-- No completeness or differentiability is needed for a nonsmooth norm objective.
example {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a:ℕ→ℝ) (ha:∀i,0≤a i) (ha0:Tendsto a atTop (𝓝 0))
    (hs:Tendsto (fun n=>∑ i∈Finset.range n,a i) atTop atTop) :
    Tendsto (fun k=>sInf {v:ℝ | ∃i∈Finset.range (k+1),‖(0:E)‖=v}) atTop (𝓝 0) := by
  have h := subgradient_best_value_tendsto (f:=fun u:E=>‖u‖) (x:=fun _=>0)
    (g:=fun _=>0) (G:=0) ha (fun i=>?_) (by simp) (by simp) 0 (by simp) ha0 hs
  · simpa using h
  · rw [mem_innerProductSubdifferentialAt_iff,←subdifferentialWithinAt_univ]
    intro y hy
    simp
