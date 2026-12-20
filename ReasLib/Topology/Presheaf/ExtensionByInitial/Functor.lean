/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Presheaf.ExtensionByInitial.Basic

/-!
# Extension by initial object: functoriality

This module establishes that the presheaf extension-by-initial-object construction is functorial
in the presheaf argument. The sheaf-level functor `j!` is owned by
`ReasLib.Topology.Sheaf.ExtensionByInitial.Basic`.
-/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace TopologicalSpace.Opens
open CategoryTheory.Limits TopCat.Opens.Subspace
open scoped ZeroObject

noncomputable section

universe w v u

namespace TopCat.Presheaf.ExtensionByInitial

variable {X : TopCat.{w}} {C : Type u} [Category.{v} C] [HasInitial C]

end TopCat.Presheaf.ExtensionByInitial

/-- Notation `jₚ!` for the presheaf-level extension-by-initial functor. -/
notation:max "jₚ! " U:max => TopCat.Presheaf.ExtensionByInitial.functor U

end

end
