/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Factorization
public import ReasLib.AlgebraicGeometry.Scheme.Reduction.Coreflection
public import ReasLib.AlgebraicGeometry.Scheme.Reduction.Over.Coreflection
import StacksCheckRecall

@[expose] public section

namespace AlgebraicGeometry.Scheme

/- Lemma 26.12.7 (1): a map from a reduced scheme factors through a closed subscheme exactly
when its range lies in the closed support. -/

#check IdealSheafData.lift

/- Lemma 26.12.7 (2): every map from a reduced scheme canonically factors through the target
reduction. -/

/- Relative companion: reductions over a fixed base have the parallel coreflection API. -/

end AlgebraicGeometry.Scheme
