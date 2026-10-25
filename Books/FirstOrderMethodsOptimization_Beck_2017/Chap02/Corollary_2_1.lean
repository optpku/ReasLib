module
public import ReasLib.Topology.Semicontinuity.EReal

@[expose] public section

universe u

variable {E : Type u} [TopologicalSpace E]

/- Corollary 2.1: a continuous real-valued function is closed, i.e. lower semicontinuous after
viewing it as an `EReal`-valued function. -/
#check (continuous_real_isClosed : ∀ {f : E → ℝ},
  Continuous f → LowerSemicontinuous (fun x ↦ (f x : EReal)))
