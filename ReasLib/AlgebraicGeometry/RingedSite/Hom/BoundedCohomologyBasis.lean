/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.AlgebraicGeometry.RingedSite.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.CategoryTheory.Sites.EnoughObjects
public import ReasLib.CategoryTheory.Sites.Cohomology.Objectwise
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Pullback bounded cohomology bases

The site-generic `CategoryTheory.GrothendieckTopology.BoundedCohomologyBasis` controls cohomology
on the selected site itself.  This companion owner records the genuinely different situation in
which a morphism `f : RingedSite.Hom X Y` selects basis objects on `Y` and tests their pullbacks along `f.base`
on `X`.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe wι w z uX vX uY vY

namespace RingedSite.Hom

namespace BoundedCohomologyBasis

end BoundedCohomologyBasis

end RingedSite.Hom

end
