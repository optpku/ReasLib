/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Sheaf
import StacksCheckRecall

/-!
# Definition 18.21.2

Compatibility facade for the category-of-elements presentation of a ringed
site localized at a sheaf.
-/

@[expose] public section

open CategoryTheory

/- Definition 18.21.2 (04J2): the localized ringed site has the
category-of-elements topology and the inverse-image structure ring. -/

/- The direct-image structure map is the adjoint transpose of the preceding
identity map, not a comparison with slice forgetful. -/

