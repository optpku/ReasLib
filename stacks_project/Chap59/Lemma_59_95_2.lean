/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CohomologicalDimension.InverseLimit
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

/- Lemma 59.95.2: if `X = lim X_i` is a directed inverse limit of quasi-compact
quasi-separated schemes with affine transition morphisms, then
`cohomologicalDimension X ≤ ⨆ i, cohomologicalDimension (X_i)`. Here `X` is the
apex `c.pt` of a limit cone on `D : OrderDual I ⥤ Scheme`. -/

/- The corresponding vanishing bound for every locally torsion abelian sheaf. -/

end
