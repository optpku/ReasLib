import ReasLib
import experiment.«optlib-merge».tests.ImageLiminfTailRecovery
noncomputable section
open Set Filter Topology InnerProductSpace
open OptlibRecovery.SubgradientView OptlibRecovery.ImageLiminf
namespace ImageTailConsumers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {x' g' : E} {x g : ℕ → E}
-- Original objective trace retains every term.
example (hf : LowerSemicontinuous f) (y : E) (hs : ∀ n, g n ∈ SubderivAt f (x n))
    (hx : Tendsto x atTop (𝓝 x')) (hg : Tendsto g atTop (𝓝 g')) :
    (OptlibRecovery.ImageGraph.fx hf y hs hx hg).x = f ∘ x := rfl
-- Inner trace has no objective, subgradient or semicontinuity hypothesis.
example (y : E) (hx : Tendsto x atTop (𝓝 x')) (hg : Tendsto g atTop (𝓝 g')) :
    Filter.liminf (OptlibRecovery.ImageGraph.gy y hx hg).x atTop = inner ℝ g' (y-x') := by
  rw [←lim_inf_eq_filter_liminf]
  exact OptlibRecovery.ImageGraph.inequ₃2 y hx hg
-- The two trace inequalities reconstruct support without using the closed graph theorem.
example (hf : LowerSemicontinuous f) (y : E) (hs : ∀ n, g n ∈ SubderivAt f (x n))
    (hx : Tendsto x atTop (𝓝 x')) (hg : Tendsto g atTop (𝓝 g')) :
    f x'+inner ℝ g' (y-x') ≤ f y :=
  (OptlibRecovery.ImageGraph.inequ₃ y hs hf hx hg).trans
    (OptlibRecovery.ImageGraph.inequ₂ y hs hf hx hg)
-- Full sequential graph closure is recovered from the trace chain, with no CompleteSpace.
example (hf : LowerSemicontinuous f) (hs : ∀ n, g n ∈ SubderivAt f (x n))
    (hx : Tendsto x atTop (𝓝 x')) (hg : Tendsto g atTop (𝓝 g')) : g' ∈ SubderivAt f x' := by
  intro y
  exact (OptlibRecovery.ImageGraph.inequ₃ y hs hf hx hg).trans
    (OptlibRecovery.ImageGraph.inequ₂ y hs hf hx hg)
end ImageTailConsumers
