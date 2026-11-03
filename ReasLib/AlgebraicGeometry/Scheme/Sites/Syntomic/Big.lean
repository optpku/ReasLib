/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic.Basic
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousRightAdjoint.Computations

/-!
# Big syntomic sheaf functors

This leaf packages the inverse-image, direct-image, and lower-shriek functors
attached to a morphism of schemes on the big syntomic slice sites.  The
underlying slice functors and their Kan-extension assumptions are owned by
`Sites.Syntomic.Basic`; the declarations here expose objectwise computation
and naturality APIs for downstream developments.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Syntomic
namespace Big

variable {S T : Scheme.{u}}

end Big
end Syntomic
end Scheme
end AlgebraicGeometry
