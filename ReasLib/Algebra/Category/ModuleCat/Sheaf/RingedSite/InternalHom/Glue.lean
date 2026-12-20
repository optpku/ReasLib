/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Internal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Gluing morphisms of module sheaves

Morphisms of module sheaves form the global sections of the internal-Hom sheaf.  Consequently,
a compatible family of morphisms after restriction to objects covering the terminal object has a
unique global realization.  The public API records this as a proposition; it does not choose a
global morphism from the sheaf condition.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Sheaf.InternalModule
open SheafOfModules.RingedSite (ringSheaf ringedSiteModuleCategory)

noncomputable section

universe u v w t

namespace SheafOfModules.RingedSite.InternalHom

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (O : Sheaf J CommRingCat.{max u v w})

/-- A global module-sheaf morphism realizes a local family when its restriction to each chosen
object is the prescribed morphism. -/
@[stacks 03EM "global realization of a local morphism family"]
def IsGluing
    {F G : ringedSiteModuleCategory J O} {I : Type t} (X : I → C)
    (f : ∀ i, F.over (X i) ⟶ G.over (X i)) (g : F ⟶ G) : Prop :=
  ∀ i, g.over (X i) = f i

-- `localFamily` and `IsGluing` contain only their displayed inputs.  Existence and uniqueness
-- remain Prop-valued, so this module never extracts morphism data from a provisional sheaf proof.

end SheafOfModules.RingedSite.InternalHom
