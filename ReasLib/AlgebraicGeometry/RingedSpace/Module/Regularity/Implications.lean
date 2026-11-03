/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Regularity
public import ReasLib.RingTheory.Sequence.QuasiRegular.Regularity
public import ReasLib.RingTheory.Sequence.QuasiRegular.Comparison

/-!
# Implications between regularity conditions for ideal sheaves

Regular ideal sheaves are Koszul-regular, Koszul-regular ideal sheaves are
`H₁`-regular, and `H₁`-regular ideal sheaves are quasi-regular.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

namespace IsRegularIdealSheaf

end IsRegularIdealSheaf

namespace IsKoszulRegularIdealSheaf

end IsKoszulRegularIdealSheaf

namespace IsH1RegularIdealSheaf

end IsH1RegularIdealSheaf

end AlgebraicGeometry.RingedSpace
