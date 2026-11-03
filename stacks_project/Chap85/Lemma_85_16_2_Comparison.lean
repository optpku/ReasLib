/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Family.Simplicial.Comparison
public import stacks_project.Chap85.Lemma_85_16_1_Localization

/-!
# Degreewise inverse image and abelian equalizer comparison for total localization

The restriction, coface, and equalizer comparison constructions are available through
this chapter import together with the localization interface.
-/

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.GrothendieckTopology.SemiRepresentableLocalization
open scoped Simplicial

namespace CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable (K : SimplicialObject (FormalCoproduct.{w} C))

/- Fiber inclusion is continuous for the stage and total topologies. -/

/- Fiber inclusion is cocontinuous for the stage and total topologies. -/

/- Fiber localization agrees with stage localization. -/

/- Fiber localization is continuous. -/

/- Total inverse image restricts degreewise to stage inverse image. -/

/- A coface followed by fiber inclusion is continuous. -/

/- Stage direct image is cocontinuous sheaf pushforward. -/

end CategoryTheory.SemiRepresentableFamily
