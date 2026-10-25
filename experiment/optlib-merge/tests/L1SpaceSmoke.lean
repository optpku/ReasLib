import ReasLib
import experiment.«optlib-merge».tests.L1SpaceRecovery
noncomputable section
open Set BigOperators
open scoped Pointwise
-- The concrete source map retains the norm of each chosen basis vector as its weight.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (i : Fin (Module.finrank ℝ E)) :
    ‖OptlibRecovery.L1.σ ((Module.finBasis ℝ E) i)‖ = ‖(Module.finBasis ℝ E) i‖ := by
  simp only [OptlibRecovery.L1.σ,Module.Basis.constrL_basis,OptlibRecovery.L1.f_eq_single,
    PiLp.norm_single,norm_norm]
-- Empty coordinate sets remain valid for the data and injectivity, without a phantom index.
example : Function.Injective (OptlibRecovery.L1.σ (α := EuclideanSpace ℝ (Fin 0))) ∧
    ‖OptlibRecovery.L1.σ (0 : EuclideanSpace ℝ (Fin 0))‖ = 0 :=
  ⟨OptlibRecovery.L1.sigma_is_injective,by simp⟩
-- The shared signed-combination interface needs no inner structure on the vector space.
example : ((1/4,-1/2) : ℝ × ℝ) ∈ convexHull ℝ
    (range ![((1,0) : ℝ × ℝ),(0,1)] ∪ -range ![((1,0) : ℝ × ℝ),(0,1)]) := by
  have h := sum_mem_convexHull_range_union_neg_of_sum_abs_le_one
    (![(1/4 : ℝ),-1/2]) (![((1,0) : ℝ × ℝ),(0,1)]) (by norm_num [Fin.sum_univ_two])
  convert h using 1 <;> norm_num [Fin.sum_univ_two]
