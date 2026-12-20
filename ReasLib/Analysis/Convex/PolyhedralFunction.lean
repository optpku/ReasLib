/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral
public import ReasLib.Data.EReal.Function

/-!
# Polyhedral functions on seminormed spaces

An extended-real-valued function on a real seminormed space is polyhedral if its
real-height epigraph is the intersection of finitely many closed halfspaces.
The halfspaces are defined by continuous linear functionals on the product of
the domain with the real height axis.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces*, Chapter 15.
-/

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
