import ReasLib
import experiment.«optlib-merge».tests.KLNoncriticalRecovery
noncomputable section
open Set Filter Topology InnerProductSpace
-- A purely topological constant objective has no positive value band, for any slope.
example {X : Type*} [TopologicalSpace X] (x : X) (slope : X → ENNReal) :
    HasKLAt (fun _ : X => 7) slope x := by
  refine ⟨1,by norm_num,univ,Filter.univ_mem,fun t => (1 : ℝ)*t,
    IsKLDesingularizer.linear (by norm_num) _,?_⟩
  intro y hy
  exact (lt_irrefl (7 : ℝ) hy.2.1).elim
-- A nonzero linear functional has KL property in an inner space without completeness.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v x : E) (hv : v ≠ 0) : HasKLAt (fun y => inner ℝ v y)
      (fun y => Metric.infEDist 0 (innerProductLimitingSubdifferentialAt (fun z => inner ℝ v z) y)) x := by
  apply hasKLAt_of_not_mem_innerProductLimitingSubdifferentialAt
  have hs : innerProductLimitingSubdifferentialAt (fun y => inner ℝ v y) x = {v} :=
    innerProductLimitingSubdifferentialAt_eq_singleton
      (fun y => (toDualMap ℝ E v).hasFDerivAt) continuous_const.continuousAt
  simpa only [hs,mem_singleton_iff] using Ne.symm hv
-- Infinite slopes are permitted by the ENNReal formulation, although their toReal is zero.
example : HasKLAt id (fun _ : ℝ => ⊤) 0 ∧ (⊤ : ENNReal).toReal = 0 := by
  refine ⟨?_,ENNReal.toReal_top⟩
  refine ⟨1,by norm_num,univ,Filter.univ_mem,fun t => (1 : ℝ)*t,
    IsKLDesingularizer.linear (by norm_num) _,?_⟩
  intro y hy
  change (1 : ENNReal) ≤ ENNReal.ofReal
    (deriv (fun t : ℝ => (1 : ℝ)*t) (y-0))*(⊤ : ENNReal)
  rw [deriv_const_mul_id,ENNReal.ofReal_one,one_mul]
  exact le_top
-- The global original KL_function can consume pointwise canonical noncritical evidence.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (h : ∀ x, (0 : E) ∉ innerProductLimitingSubdifferentialAt f x) :
    OptlibRecovery.KL.KL_function f := by
  intro x hx
  exact (OptlibRecovery.KL.KL_point_iff_hasKLAt f x).mpr
    (hasKLAt_of_not_mem_innerProductLimitingSubdifferentialAt (h x))
