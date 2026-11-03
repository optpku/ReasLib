/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Standard
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Small.Ringed
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction

/-!
# Pushforward of quasi-coherent modules on small standard scheme sites

This module restricts module pushforward along a qcqs scheme morphism to the
full subcategories of quasi-coherent module sheaves on the selected small
Zariski or étale site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.SmallStandardTopology.QCoh

variable {S T : Scheme.{u}}

namespace pushforward

end pushforward

end AlgebraicGeometry.SmallStandardTopology.QCoh
