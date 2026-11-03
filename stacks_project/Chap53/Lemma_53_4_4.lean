/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Curve.FieldChange
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace DerivedQCoh
namespace ProperDualizingComplex

/- Lemma 53.4.4 (1): if the structure morphism of a proper scheme of dimension at
most one factors through the spectrum of another field, its proper dualizing complex
and curve dualizing module agree with those attached to the factored morphism. -/

/- Lemma 53.4.4 (2): after extending the ground field of a proper scheme of
dimension at most one, derived pullback of its proper dualizing complex and ordinary
pullback of its curve dualizing module agree with the corresponding objects on the
base-changed scheme. -/

end ProperDualizingComplex
end DerivedQCoh
end Scheme
end AlgebraicGeometry
