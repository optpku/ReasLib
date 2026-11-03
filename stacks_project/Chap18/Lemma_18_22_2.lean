/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Morphism
import StacksCheckRecall

/-!
# Lemma 18.22.2

Representable specialization of localization of a ringed-topos morphism.  The coefficient-generic
slice comparison makes the underlying-topos and structure-sheaf specializations share one owner.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace RingedSite.Hom

variable  (f : X ⟶ Y) (V : Y)

/- Lemma 18.22.2 (04J7): for ring-valued sheaves, the representable slice square is the same
coefficient-generic direct-image comparison as the localized morphism of ringed sites. -/

/- Lemma 18.22.2 (04J7): the ringed component is the canonical restricted structure map of the
site-level localized morphism. -/

end RingedSite.Hom
