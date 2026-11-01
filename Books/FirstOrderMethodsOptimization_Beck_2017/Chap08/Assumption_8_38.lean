import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import ReasLib.Optimization.Algorithms.Subgradient.ProjectedAssumptions

universe u

/- Assumption 8.38 -/
#check (IncrementalProjectedSubgradientAssumptions : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}, (Fin m → E → EReal) → Set E → Type)
#check (IncrementalProjectedSubgradientAssumptions.bound : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} {f : Fin m → E → EReal} {C : Set E}, IncrementalProjectedSubgradientAssumptions f C → ℝ)
