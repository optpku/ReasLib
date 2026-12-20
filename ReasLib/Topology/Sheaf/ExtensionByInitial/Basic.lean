/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Presheaf.ExtensionByInitial.Functor

/-!
# Sheaf extension by an initial object

This module owns the sheaf-level extension-by-initial-object functor along an open-subspace
inclusion. The underlying presheaf construction `jₚ!` is owned by
`TopCat.Presheaf.ExtensionByInitial`.
-/

@[expose] public section

open CategoryTheory TopCat TopologicalSpace
open CategoryTheory.Limits
open TopCat.Opens.Subspace

noncomputable section

universe w v u

namespace TopCat.Sheaf.ExtensionByInitial

variable {X : TopCat.{w}} {C : Type u} [Category.{v} C] [HasInitial C]
variable [CategoryTheory.HasWeakSheafify (Opens.grothendieckTopology X) C]

end TopCat.Sheaf.ExtensionByInitial

/-- Notation `j!` for the sheaf-level extension-by-initial functor. -/
notation:max "j! " U:max => TopCat.Sheaf.ExtensionByInitial.functor U

end

end
