/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.RegularImmersion.Implications
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Transitivity.Splitting

/-!
# Permanence of regular immersions along split conormal transitivity

For composable immersions of algebraic spaces, locally split conormal
transitivity allows regularity of the composite to descend to the first
morphism under the appropriate finite-presentation hypotheses.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

open Hom.Conormal.Transitivity

namespace IsQuasiRegularImmersion

end IsQuasiRegularImmersion

namespace IsH1RegularImmersion

end IsH1RegularImmersion

namespace IsKoszulRegularImmersion

end IsKoszulRegularImmersion

end AlgebraicGeometry.AlgebraicSpace
