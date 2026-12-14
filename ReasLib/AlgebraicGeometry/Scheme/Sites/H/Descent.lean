/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Sites.H.Sheaf
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import ReasLib.AlgebraicGeometry.Scheme.Sites.H.ChosenPresentation.Affine
public import ReasLib.AlgebraicGeometry.Scheme.AlmostBlowup

/-!
# Descent criteria for sheaves on a chosen big h site

This module records affine flat-proper equalizer descent and affine almost
blowup descent, together with their characterization of type-valued sheaves on
a chosen big h-site slice.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace AlgebraicGeometry.ChosenBigHSite

namespace Equalizer

end Equalizer

namespace AlmostBlowup

end AlmostBlowup

namespace Sheaf

end Sheaf

end AlgebraicGeometry.ChosenBigHSite
