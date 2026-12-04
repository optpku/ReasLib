/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation.Limits
public import ReasLib.AlgebraicGeometry.Scheme.Sites.H.ChosenPresentation
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ph.AbsoluteWeakNormalization
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ringed
public import ReasLib.CategoryTheory.Sites.Sheafification.Map

/-!
# Sites and sheafification for absolute weak normalization

This module collects imports for studying global sections after absolute weak
normalization on the `ph` site, together with chosen presentations of big
sites, their slices, and the ringed structures on standard scheme sites. It
also re-exports the criterion for a map of presheaves to exhibit its target
as a sheafification: the target is a sheaf and sheafification inverts the map.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.AbsoluteWeakNormalization

end AlgebraicGeometry.AbsoluteWeakNormalization
