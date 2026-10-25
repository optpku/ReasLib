import ReasLib.Analysis.Convex.Subdifferential.Within.Existence
import ReasLib.Analysis.Convex.Subdifferential.Within.Real
import experiment.«optlib-merge».tests.BanachDataRecovery
noncomputable section
open Set
namespace OptlibRecovery.Banach
variable {E : Type*} [SeminormedAddCommGroup E]
variable {f : E → ℝ} {x : E} {s : Set E}

lemma EpigraphInterior_existence (hc : ContinuousOn f (interior s)) (hx : x ∈ interior s) :
    ∀ t > f x, (x, t) ∈ interior {p : E × ℝ| p.1 ∈ s ∧ f p.1 ≤ p.2} := by
  intro t ht
  exact mem_interior_epigraph_of_continuousAt
    (hc.continuousAt (isOpen_interior.mem_nhds hx)) hx ht

lemma mem_epi_frontier : ∀ y ∈ interior s, (y, f y) ∈
    frontier {p : E × ℝ| p.1 ∈ s ∧ f p.1 ≤ p.2} := by
  intro y hy
  exact mem_frontier_epigraph (interior_subset hy)

lemma Continuous_epi_open {f₁ : E → ℝ} (hcon : ContinuousOn f₁ univ) :
    IsOpen {(x, y) : E × ℝ | y > f₁ x} := by
  exact isOpen_lt ((continuousOn_univ.mp hcon).comp continuous_fst) continuous_snd

variable [NormedSpace ℝ E]

theorem Banach_SubderivWithinAt.Nonempty (hf : ConvexOn ℝ s f)
    (hc : ContinuousOn f (interior s)) (hx : x ∈ interior s) :
    Set.Nonempty (Banach_SubderivWithinAt f s x) := by
  rw [Banach_SubderivWithinAt_eq]
  exact hf.subdifferentialWithinAt_nonempty
    (hc.continuousAt (isOpen_interior.mem_nhds hx)) hx

end OptlibRecovery.Banach
