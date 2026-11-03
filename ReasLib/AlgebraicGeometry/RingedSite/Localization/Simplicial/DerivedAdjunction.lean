/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Terminal
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Adjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings.Small

/-!
# Derived module adjunction for simplicial augmentations
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w

namespace RingedSite.Localization.AtSimplicialSR



section Simplicial

variable [UnivLE.{max ι u v, w}] [UnivLE.{max u v, w}]

end Simplicial

variable [UnivLE.{max ι u v, w}] [UnivLE.{max u v, w}]

end RingedSite.Localization.AtSimplicialSR
