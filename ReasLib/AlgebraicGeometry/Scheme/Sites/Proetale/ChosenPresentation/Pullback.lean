/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.ChosenPresentation.Limits
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.ChosenPresentation.Big
public import ReasLib.CategoryTheory.Sites.MorphismOfSites

/-!
# Small pro-étale base change on a chosen site

Base change sends a weakly étale object `U / S` in a chosen
big pro-étale presentation to the fibre product `U ×_S T / T` along a carrier
morphism `f : T ⟶ S`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty

noncomputable section

universe u v w

namespace AlgebraicGeometry.ChosenBigProetaleSite

end AlgebraicGeometry.ChosenBigProetaleSite
