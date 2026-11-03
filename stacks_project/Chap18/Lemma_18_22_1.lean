/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Morphism
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Localization
import StacksCheckRecall

/-!
# Lemma 18.22.1

Compatibility facade for localization of a site-presented ringed-topos morphism at an arbitrary
sheaf.  The slice construction is owned generically by `LeftExactAdjunction.localization`; the
forgotten structure-sheaf map is owned by the ringed specialization in `ReasLib`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped MorphismOfTopoiIn

noncomputable section

universe uX vX uY vY w

namespace RingedSite.Hom

variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vX, w}]

/- Lemma 18.22.1 (04IF): the underlying localized morphism is the canonical localization of
`f⁻¹ ⊣ f_*` at `G`. -/

/- Lemma 18.22.1 (04IF): its inverse image sends an object over `G` by applying `f⁻¹` to
the structure map. -/

/- Lemma 18.22.1 (04IF): localized direct image commutes with the slice-product structure
sheaf. -/

/- Lemma 18.22.1 (04IF): the localized forgotten structure-sheaf map is induced functorially
from `f.underlyingDirectImageMap`. -/

/- Lemma 18.22.1 (04IF): in the representable case the site-level structure map is the canonical localization formula
from Lemma 18.20.1. -/

end RingedSite.Hom
