/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.RightAdjoint.ProperFlat
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.RingedSpace.ModuleDerived.KFlat
open RingedSite.Hom.DerivedAdjunction

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Hom
namespace NormalizedDualizingComplex

/- Remark 48.20.13: for a flat proper morphism `f : X ⟶ Y` of schemes of finite
type over the Noetherian pair `(S, ωS)`, the normalized dualizing complex `ωX` is
isomorphic to `Lf^*ωY ⊗ᴸ ωX/Y`. Here the intermediate term is `a.obj ωY`, and
`ωX/Y` is `DerivedQCoh.relativeDualizingComplex f' a aAdjunction = a.obj 𝒪_Y`. -/

end NormalizedDualizingComplex
end Hom
end Scheme
end AlgebraicGeometry
