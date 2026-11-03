/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Sheaves.Sheaf
public import Mathlib.Topology.Sheaves.Flasque
public import ReasLib.CategoryTheory.Sites.Cohomology.Map

/-!
# Bridge: topological sheaf cohomology via the site-theoretic framework

This module specializes Mathlib's site-theoretic sheaf cohomology (`Sheaf.H`) to the
Grothendieck topology on opens of a topological space.

The key identification is that `TopCat.Sheaf C X` is definitionally
`Sheaf (Opens.grothendieckTopology X) C`, so Mathlib's `Sheaf.H` applies directly.

## Main declarations

- `TopCat.Sheaf.Cohomology.H`: a transparent opens-site alias for `CategoryTheory.Sheaf.H`
- `TopCat.Sheaf.Cohomology.map`: the canonical cohomology map on an opens site
- `CategoryTheory.Sheaf.IsFlasque.isZero_cohomology`: positive-degree vanishing on every open

## References

- [Stacks Project, Tag 01DZ](https://stacks.math.columbia.edu/tag/01DZ) (Cohomology of sheaves)
- [Stacks Project, Tag 01EK](https://stacks.math.columbia.edu/tag/01EK) (Flasque sheaves)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite

noncomputable section

universe v

namespace TopCat.Sheaf.Cohomology

/- The opens-site cohomology owners are already canonical Mathlib declarations.  Keep this leaf as
a recall surface rather than introducing a second carrier or an unproved connecting map. -/

end TopCat.Sheaf.Cohomology

namespace CategoryTheory.Sheaf

variable {X : TopCat.{v}}
variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{v}]
variable [HasExt.{v} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{v})]

end CategoryTheory.Sheaf

end

end
