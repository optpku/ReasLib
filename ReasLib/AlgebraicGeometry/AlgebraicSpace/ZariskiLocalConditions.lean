/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiCover.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PropertyAlpha
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PropertyBeta
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Reasonable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.VeryReasonable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsScheme

/-!
# Zariski locality of conditions on algebraic spaces

These results state that the listed properties of an algebraic space descend
from an explicit Zariski covering.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

namespace HasPropertyAlpha

end HasPropertyAlpha

namespace HasPropertyBeta

end HasPropertyBeta

namespace IsDecent

end IsDecent

namespace IsReasonable

end IsReasonable

namespace IsVeryReasonable

end IsVeryReasonable

namespace IsAbsolutelyZariskiLocallyQuasiSeparated

end IsAbsolutelyZariskiLocallyQuasiSeparated

namespace IsScheme

end IsScheme

end AlgebraicGeometry.AlgebraicSpace
