/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Standard
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Pullback.Module
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Small.Ringed
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction

/-!
# Pullback of quasi-coherent modules on standard scheme sites

This module restricts the canonical module pullback functors to the full
subcategories of quasi-coherent module sheaves on standard big sites and on
the selected small Zariski or étale site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.StandardTopology.Big.QCoh

variable {S T : Scheme.{u}}

namespace pullback

end pullback

end AlgebraicGeometry.StandardTopology.Big.QCoh

namespace AlgebraicGeometry.SmallStandardTopology.QCoh

variable {S T : Scheme.{u}}

namespace pullback

end pullback

end AlgebraicGeometry.SmallStandardTopology.QCoh
