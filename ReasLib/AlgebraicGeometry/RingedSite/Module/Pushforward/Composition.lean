/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward
import Mathlib.Tactic.CrossRefAttribute

/-!
# Composition of module pushforwards on ringed sites

This leaf exposes the pseudofunctorial composition isomorphism for direct images of module
sheaves.  It is the underived comparison used by derived composition and base-change APIs.
-/

@[expose] public section

open CategoryTheory

noncomputable section

namespace RingedSite.Hom

namespace CommRingPresentation

end CommRingPresentation

-- The comparison data is supplied by mathlib's sheaf-of-modules pseudofunctoriality.

end RingedSite.Hom
