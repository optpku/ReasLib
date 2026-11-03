/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Hom
import StacksCheckRecall

@[expose] public section

/-!
# Definition 18.7.1

Source-facing checks for site-presented ringed topoi and their arbitrary morphisms.
-/

open CategoryTheory

universe uX vX uY vY uZ vZ w

namespace RingedSite

/- Definition 18.7.1 (01D3) (1): a site-presented ringed topos consists of a site and its
structure sheaf. -/

/- Definition 18.7.1 (01D3) (2): an arbitrary morphism of ringed topoi consists of an underlying
morphism of topoi and the canonical inverse-image map of structure sheaves
`f⁻¹𝒪_Y ⟶ 𝒪_X`.  Its direct-image form is derived by the ring-level adjunction. -/

/- Definition 18.7.1 (01D3) (3): arbitrary morphisms of ringed topoi compose. -/

end RingedSite
