/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Torsion
import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Curve.GlobalGeneration

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.DerivedQCoh

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace DerivedQCoh
namespace ProperDualizingComplex

/- Lemma 53.6.6: in Situation 53.6.2, suppose that `X` is integral and that
`0 ⟶ curveDualizingModule X.hom ⟶ F ⟶ Q ⟶ 0` is a short exact sequence of
coherent modules. If `F` is torsion free, `moduleSupport Q` has topological
Krull dimension zero, and `H⁰(X, Q)` has dimension at least two over `k`, then
`F` is globally generated. -/

end ProperDualizingComplex
end DerivedQCoh
end Scheme
end AlgebraicGeometry
