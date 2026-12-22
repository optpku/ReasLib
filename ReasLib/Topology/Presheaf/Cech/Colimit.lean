/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.Grp.Ulift
public import ReasLib.Topology.Presheaf.Cech.Refinement
public import Mathlib.Tactic.CrossRefAttribute
import ReasLib.Tactic.StacksAttribute

/-!
# Čech cohomology as an open-cover refinement colimit

The coefficient-valued refinement diagram is lifted by one universe before taking its colimit.
This keeps the universes of the ambient space, cover indices, and coefficients independent while
placing the refinement category inside the target universe.  Evaluation at a coefficient
presheaf recovers the corresponding fixed-coefficient colimit up to canonical isomorphism.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open CategoryTheory.Limits

noncomputable section

universe w v u

namespace TopCat.Presheaf.Cech.Colimit

variable {X : TopCat.{u}}

add_to_stacks 09UZ "universe lift for open-cover Cech cohomology" AddCommGrpCat.uliftFunctor

/-- Postcomposition by `AddCommGrpCat.uliftFunctor` on functors of the coefficient presheaf. -/
@[stacks 09UZ "coefficient lift for open-cover Cech cohomology"]
abbrev coefficientLift :
    (X.Presheaf AddCommGrpCat.{max u v w} ⥤ AddCommGrpCat.{max u v w}) ⥤
      (X.Presheaf AddCommGrpCat.{max u v w} ⥤
        AddCommGrpCat.{max (u + 1) (v + 1) (w + 1)}) :=
  (Functor.whiskeringRight
    (X.Presheaf AddCommGrpCat.{max u v w}) AddCommGrpCat.{max u v w}
    AddCommGrpCat.{max (u + 1) (v + 1) (w + 1)}).obj
      AddCommGrpCat.uliftFunctor.{max (u + 1) (v + 1) (w + 1), max u v w}

namespace cohomologyFunctor

end cohomologyFunctor

namespace cohomologyFunctor.objIsoColimit

end cohomologyFunctor.objIsoColimit

end TopCat.Presheaf.Cech.Colimit

