/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.TypeConditions
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.TypeLocality

/-!
# Local types of formal algebraic spaces on a chosen big fppf site

This module re-exports the affine type conditions for formal algebraic spaces,
including countable indexing, classicality, adicity, weak adicity, and
Noetherianity. It also re-exports the étale locality results that allow countable
indexing, countable indexing together with classicality, weak adicity, and
Noetherianity to be checked on a single affine étale atlas.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open CategoryTheory.Functor Opposite
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v

namespace AlgebraicGeometry

namespace IsLocallyCountablyIndexed

end IsLocallyCountablyIndexed

namespace IsLocallyClassical

end IsLocallyClassical

namespace IsLocallyCountablyIndexed

end IsLocallyCountablyIndexed

namespace IsLocallyWeaklyAdic

end IsLocallyWeaklyAdic

namespace IsFormalAlgebraicSpace

namespace IsLocallyNoetherian

end IsLocallyNoetherian

end IsFormalAlgebraicSpace

end AlgebraicGeometry
