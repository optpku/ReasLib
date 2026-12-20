/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization.CategoryOfElements
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.Algebra.Category.Ring.Sheaf.Internal
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous.SheafCompose
import Mathlib.Tactic.CrossRefAttribute

/-!
# Localization of a ringed site at a sheaf

This module owns the category-of-elements presentation of localization at an
arbitrary set-valued sheaf.  The localized structure ring is defined in
inverse-image form.  Its direct-image structure map is only the adjoint
transpose of that explicit identity map.  The resulting ringed-topos
morphism is bundled with the category-of-elements morphism of topoi and its
canonical coefficient-forgetful comparison.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace RingedSite.Localization.AtSheaf

section CategoryOfElements

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

section DirectImage

end DirectImage

end CategoryOfElements

section SliceTopos

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

end SliceTopos

section Representable

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C]
variable {J : GrothendieckTopology C}

/-- Lemma 18.21.3 (04J3): in a representable localization, the structure map
is the canonical map from a ring sheaf to the pushforward of its restriction
to the slice site. -/
@[stacks 04J3 "structure map"]
abbrev representableStructureMap
    (O : Sheaf J RingCat.{max u v}) (U : C) :
    O ⟶
      ((Over.star U).sheafPushforwardContinuous
        RingCat.{max u v} J (J.over U)).obj (O.over U) :=
  SheafOfModules.pushforwardOver U

end Representable

end RingedSite.Localization.AtSheaf
