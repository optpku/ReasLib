module

public import ReasLib.Analysis.Calculus.Gateaux.LineDeriv
public import ReasLib.Analysis.Normed.DirectionalContinuity
import ReasLib.Analysis.Calculus.LineDeriv.FDeriv

public section

variable {E G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Gâteaux differentiability at a point of an open set implies continuity along
every line through that point within the parameters that remain in the set. -/
theorem alongLineWithinAt_of_gateauxDifferentiableWithinAt
    {D : Set E} {F : E → G} {x : E}
    (hG : GateauxDifferentiableOnOpenAt ℝ D F x) :
    AlongLineWithinAt ContinuousWithinAt D F x := by
  rcases hG with ⟨_, hx, A, hA⟩
  refine ⟨hx, ?_⟩
  intro d
  -- A within-set line derivative gives within-set continuity along the same line.
  exact (hA d).continuousWithinAt

/-- On an open set, a Gâteaux derivative field that is continuous on the set
is a Fréchet derivative field at every point of the set. -/
theorem hasFDerivAt_of_gateauxDerivative_continuousOn
    {D : Set E} (F : E → G) (F' : E → E →L[ℝ] G)
    (hD_open : IsOpen D)
    (hGateaux : ∀ x ∈ D, IsGateauxDerivativeWithinAt ℝ D F x (F' x))
    (hcont : ContinuousOn F' D) :
    ∀ x ∈ D, HasFDerivAt F (F' x) x := by
  intro x hx
  exact hasFDerivAt_of_hasLineDerivAt_of_continuousWithinAt (hD_open.mem_nhds hx)
    (fun y hy d ↦ (hGateaux y hy d).hasLineDerivAt (hD_open.mem_nhds hy))
    (hcont x hx)
