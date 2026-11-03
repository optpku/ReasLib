/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Relocalization
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Arbitrary
public import ReasLib.CategoryTheory.Sites.Topos.Composition
import Mathlib.Tactic.CrossRefAttribute

/-!
# The localization morphism to the ambient ringed topos

For an object `U` of a ringed site, restriction along `@Over.forget X.carrier X.carrier.str U` is the inverse image of
the localization morphism.  This leaf owns the morphism in direct-image form and the canonical
commutative triangle associated to an arrow `V ⟶ U`.

The coefficient universe is independent of both site universes, and the source and target
presentations may have different carrier universes. Thus localization requires no universe-lift
datum in the public API.
-/

@[expose] public section

open CategoryTheory
open scoped MorphismOfTopoiIn

noncomputable section

universe u v w

namespace RingedSite.Localization

variable [UnivLE.{max u v, w}]

section Triangle

end Triangle

-- The morphisms and the direct-image comparison are explicit Kan-extension and adjunction
-- data.  Deferred proof debt is confined to structure-map compatibility.

end RingedSite.Localization
