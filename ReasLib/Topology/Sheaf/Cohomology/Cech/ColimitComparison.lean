/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Topology.Presheaf.Cech.Colimit
public import Mathlib.Topology.Sheaves.Flasque
public import ReasLib.CategoryTheory.Sites.Cohomology.Map
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison from global Cech cohomology to sheaf cohomology

The open-cover refinement diagram is first restricted from additive presheaves to additive
sheaves. A refinement-natural family of coverwise comparison maps then gives a concrete cocone,
and hence a comparison from the refinement colimit to global sheaf cohomology.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open CategoryTheory.Limits

noncomputable section

universe w v u

namespace TopCat.Sheaf.Cohomology.Cech

variable {X : TopCat.{u}}

/-- Postcomposition by the canonical universe lift for functors of an additive sheaf. -/
@[stacks 09UZ "sheaf coefficient lift for open-cover Cech cohomology"]
abbrev coefficientLift (X : TopCat.{u}) :
    (X.Sheaf AddCommGrpCat.{max u v w} ⥤
      AddCommGrpCat.{max u v w}) ⥤
      (X.Sheaf AddCommGrpCat.{max u v w} ⥤
        AddCommGrpCat.{max (u + 1) (v + 1) (w + 1)}) :=
  (Functor.whiskeringRight
    (X.Sheaf AddCommGrpCat.{max u v w})
    AddCommGrpCat.{max u v w}
    AddCommGrpCat.{max (u + 1) (v + 1) (w + 1)}).obj
      AddCommGrpCat.uliftFunctor.{max (u + 1) (v + 1) (w + 1), max u v w}

namespace cohomologyFunctorIso

end cohomologyFunctorIso

section Target

variable (X : TopCat.{u})
variable
  [h_sheafify : HasSheafify (Opens.grothendieckTopology X)
    AddCommGrpCat.{max u v w}]
  [h_ext : HasExt.{max u v w}
    (X.Sheaf AddCommGrpCat.{max u v w})]

/-- Global sheaf cohomology in degree `p`, functorially in the coefficient sheaf. -/
@[stacks 09UZ "global sheaf cohomology target for the Cech comparison"]
abbrev targetCohomology (p : ℕ) :
    X.Sheaf AddCommGrpCat.{max u v w} ⥤
      AddCommGrpCat.{max u v w} :=
  @CategoryTheory.Sheaf.functorH.{max u v w, max u v w, u, u}
    (Opens X) (inferInstanceAs (Category.{u} (Opens X)))
    (Opens.grothendieckTopology X)
    h_sheafify h_ext p

/-- Global sheaf cohomology lifted to the universe of the open-cover refinement colimit. -/
@[stacks 09UZ "universe-lifted sheaf cohomology target for the Cech comparison"]
abbrev liftedTargetCohomology (p : ℕ) :
    X.Sheaf AddCommGrpCat.{max u v w} ⥤
      AddCommGrpCat.{max (u + 1) (v + 1) (w + 1)} :=
  targetCohomology.{w, v, u} X p ⋙
    AddCommGrpCat.uliftFunctor.{max (u + 1) (v + 1) (w + 1), max u v w}

/-- The constant refinement diagram with value global sheaf cohomology. -/
@[stacks 09UZ "constant sheaf cohomology target on open-cover refinements"]
abbrev refinementComparisonTarget (p : ℕ) :
    OpenCover.RefinementCategory.{v} X ⥤
      (X.Sheaf AddCommGrpCat.{max u v w} ⥤
        AddCommGrpCat.{max u v w}) :=
  (Functor.const (OpenCover.RefinementCategory.{v} X)).obj
    (targetCohomology.{w, v, u} X p)

/-- The constant lifted refinement diagram with value global sheaf cohomology. -/
@[stacks 09UZ "constant lifted sheaf cohomology target on open-cover refinements"]
abbrev liftedComparisonTarget (p : ℕ) :
    OpenCover.RefinementCategory.{v} X ⥤
      (X.Sheaf AddCommGrpCat.{max u v w} ⥤
        AddCommGrpCat.{max (u + 1) (v + 1) (w + 1)}) :=
  (Functor.const (OpenCover.RefinementCategory.{v} X)).obj
    (liftedTargetCohomology.{w, v, u} X p)

end Target

section Comparison

variable
  [h_sheafify : HasSheafify (Opens.grothendieckTopology X)
    AddCommGrpCat.{max u v w}]
  [h_ext : HasExt.{max u v w}
    (X.Sheaf AddCommGrpCat.{max u v w})]

namespace RefinementComparison

end RefinementComparison

namespace Comparison

end Comparison

end Comparison

end TopCat.Sheaf.Cohomology.Cech

