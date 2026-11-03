/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Curve.Vanishing
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.DerivedQCoh

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace DerivedQCoh
namespace ProperDualizingComplex

/- Lemma 53.6.3: in Situation 53.6.2, for a coherent exact sequence from the
curve dualizing module to `F` ending in `Q ⟶ 0` and with `H¹(X, Q) = 0`, either
`H¹(X, F) = 0` or `F` is isomorphic to the biproduct of the curve dualizing module
and `Q`.
-/

/- Lemma 53.6.3 (support-dimension corollary): zero-dimensional support supplies the vanishing
hypothesis for `Q`.
-/

end ProperDualizingComplex
end DerivedQCoh
end Scheme
end AlgebraicGeometry
