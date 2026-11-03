/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.Cech.Refinement
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Cech.Colimit

/-!
# Hypercovering Cech cohomology as a refinement colimit

The refinement diagram is lifted by one universe before taking its pointwise colimit.  This
reflects the smallness bound for the collection of hypercoverings and keeps the colimit itself
canonical, rather than asking downstream users to supply a colimit presentation.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory

open Limits

namespace Hypercovering.Cech

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasPullbacks C]

section Cohomology

variable [HasWeakSheafify J AddCommGrpCat.{max w v}]

namespace cohomologyFunctor

end cohomologyFunctor

namespace cohomologyFunctor.objIsoColimit

end cohomologyFunctor.objIsoColimit

end Cohomology

end Hypercovering.Cech

end CategoryTheory
