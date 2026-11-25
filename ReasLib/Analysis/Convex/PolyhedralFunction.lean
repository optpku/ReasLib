module

public import ReasLib.Analysis.Convex.Polyhedral
public import ReasLib.Data.EReal.Function

@[expose] public section

namespace ERealFunction

variable {H : Type u} [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- An extended-real-valued function on a real seminormed space is polyhedral when its
real-height epigraph is a finite intersection of closed half-spaces cut out by continuous
linear functionals on `H × ℝ`. -/
def Polyhedral (f : H → EReal) : Prop :=
  (realEpigraph f).IsPolyhedralByFunctionals

/-- An extended-real-valued function is polyhedral exactly when its real-height epigraph
is polyhedral by continuous linear functionals. -/
theorem polyhedral_iff {f : H → EReal} :
    Polyhedral f ↔ (realEpigraph f).IsPolyhedralByFunctionals :=
  Iff.rfl

end ERealFunction
