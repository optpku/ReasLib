/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.AffinePresentation
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.AffineTypes
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale

/-!
# Local countable indexing, adic and Noetherian types of formal algebraic spaces

These properties use representable etale atlases on the same functor-of-points carrier
as the canonical formal-space definition, with the canonical compatible affine presentations.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

namespace IsLocallyCountablyIndexed

end IsLocallyCountablyIndexed

namespace IsLocallyAdicStar

end IsLocallyAdicStar

namespace IsAdicStarAffine

end IsAdicStarAffine

namespace IsLocallyNoetherian

end IsLocallyNoetherian

namespace IsNoetherianAffine

end IsNoetherianAffine

end AlgebraicGeometry.FormalAlgebraicSpace

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace.IsCountablyIndexedAffine

end AlgebraicGeometry.AffineFormalAlgebraicSpace.IsCountablyIndexedAffine
