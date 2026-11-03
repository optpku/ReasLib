/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFormula.Flat

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Hom
namespace DimensionFormula

/- Lemma 42.13.1 (1), with the authorized correction: a nonempty closed inverse
image has `δ`-dimension equal to that of the closure of the intersection of the
closed subset with the morphism's range, plus the relative dimension `r`. -/

/- Lemma 42.13.1: the upper-bound consequence of the corrected formula. -/

/- Lemma 42.13.1: equality with the entire closed subset under surjectivity. -/

/- Lemma 42.13.1 (2): every irreducible component of the inverse image of an
irreducible closed subset dominates that subset. -/

/- Lemma 42.13.1 (3): every irreducible component of the inverse image of an
irreducible closed subset has `δ`-dimension shifted by the relative dimension `r`. -/

end DimensionFormula
end Hom
end Scheme
end AlgebraicGeometry
