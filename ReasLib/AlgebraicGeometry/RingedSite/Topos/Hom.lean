/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.StructureSheaf
public import ReasLib.CategoryTheory.Sites.Topos.InternalRing
import Mathlib.Tactic.CrossRefAttribute

/-!
# Arbitrary morphisms of ringed topoi

A morphism between site-presented ringed topoi consists of an underlying morphism of topoi and
a morphism from the canonical ring-valued inverse image of the target structure sheaf to the
source structure sheaf.  Direct-image presentations are converted through the canonical
internal-ring adjunction, so auxiliary choices of a ring-valued direct image are not retained in
the core structure.
-/

@[expose] public section

open CategoryTheory
open scoped MorphismOfTopoiIn

noncomputable section

universe uX vX uY vY uZ vZ w

namespace RingedSite

namespace ToposHom

namespace Direct

open CategoryTheory.Sheaf.InternalRing

end Direct

-- Every non-Prop field is an explicit inverse-image map or a mate under the canonical
-- internal-ring adjunction; no ring-valued direct-image choice remains in `ToposHom`.

end ToposHom

end RingedSite
