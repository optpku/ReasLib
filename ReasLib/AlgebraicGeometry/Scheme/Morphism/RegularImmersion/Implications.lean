/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Regularity.Implications
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion

/-!
# Implications between regularity conditions for immersions

Regular immersions are Koszul-regular, Koszul-regular immersions are
`H₁`-regular, and `H₁`-regular immersions are quasi-regular.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

namespace IsRegularImmersion

end IsRegularImmersion

namespace IsKoszulRegularImmersion

end IsKoszulRegularImmersion

namespace IsH1RegularImmersion

end IsH1RegularImmersion

end AlgebraicGeometry
