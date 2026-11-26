module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import ReasLib.Data.EReal.Function
public import ReasLib.Optimization.Proximal.Norm
import Mathlib.Analysis.Normed.Module.Convex

public section

noncomputable section

universe u

namespace LorentzCone

variable {E : Type u} [NormedAddCommGroup E]

/-- A pair `(x, t)` belongs to the Lorentz cone, the real epigraph of the unit norm
penalty, exactly when `‖x‖ ≤ t`. -/
@[simp] theorem mem_iff (x : E) (t : ℝ) :
    (x, t) ∈ realEpigraph (norm_penalty 1) ↔ ‖x‖ ≤ t := by
  simp [realEpigraph, norm_penalty]

variable [InnerProductSpace ℝ E]

/-- The Lorentz cone is convex, since it is the epigraph of the convex norm function. -/
lemma convex :
    Convex ℝ (realEpigraph (norm_penalty 1 : E → EReal)) := by
  -- Rewrite to the ordinary real-valued epigraph of the norm, where convexity is standard.
  have hnorm : ConvexOn ℝ Set.univ (fun y : E ↦ ‖y‖) :=
    convexOn_norm convex_univ
  have hepigraph : Convex ℝ {p : E × ℝ | p.1 ∈ Set.univ ∧ ‖p.1‖ ≤ p.2} :=
    hnorm.convex_epigraph
  simpa [realEpigraph, norm_penalty] using hepigraph

end LorentzCone
