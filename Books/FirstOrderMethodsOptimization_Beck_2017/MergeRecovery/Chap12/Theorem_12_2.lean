import FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_3
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_15
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_1
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_1_1
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_2
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_4
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_2
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap04.Theorem_4_6
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap12.Lemma_12_3
import Mathlib.Analysis.InnerProductSpace.Adjoint
import ReasLib.MergeRecovery.PrivateAccess

universe u v

noncomputable section

open Set
open InnerProductSpace (toDual toDualMap)

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/- Helper for Theorem 12.2: the relative interiors of two block domains combine to the product
relative interior. -/
private noncomputable def source0_localZeroCaseValue
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (f g : W → EReal) : W → EReal :=
  fun d ↦ sInf (Set.range fun u : W ↦ f u + g (u + d))

/- Helper for Theorem 12.2: any feasible pair `(u, u + d)` places `d` in the effective domain of
the local perturbation value function. -/
private noncomputable def source0_splitZeroCaseValue
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) : E × V → EReal :=
  source0_localZeroCaseValue
    (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd))
    (extendedIndicator (Set.univ.graphOn A))

/- Helper for Theorem 12.2: evaluating the split zero-case owner at `0` recovers the split
Fenchel primal infimum. -/
private def source0_graphDual
    (A : E →ₗ[ℝ] V) (y : Module.Dual ℝ V) :
    Module.Dual ℝ (E × V) :=
  (A.dualMap y).comp (LinearMap.fst ℝ E V) -
    y.comp (LinearMap.snd ℝ E V)

/- Helper for Theorem 12.2: evaluating the graph-compatible dual vector gives
`⟨Aᵀ y, x⟩ - ⟨y, z⟩`. -/
end
