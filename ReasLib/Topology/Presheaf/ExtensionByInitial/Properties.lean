/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Presheaf.ExtensionByInitial.Functor

/-!
# Properties of presheaf extension by an initial object

This module owns the adjunction and full-faithfulness API for extension by an initial object
along an open-subspace inclusion. The underlying construction is owned by
`TopCat.Presheaf.ExtensionByInitial`.
-/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace
open CategoryTheory.Limits
open TopCat.Opens.Subspace

noncomputable section

universe w u

variable {X : TopCat.{w}}
variable {C : Type u} [Category.{w} C] [HasInitial C] [HasColimits C]

namespace TopCat.Presheaf.ExtensionByInitial.Properties

end TopCat.Presheaf.ExtensionByInitial.Properties

end

end
