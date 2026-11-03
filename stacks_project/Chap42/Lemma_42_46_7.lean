/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.Triangulated

@[expose] public section

open CategoryTheory
open CategoryTheory.Pretriangulated

noncomputable section

universe u

namespace AlgebraicGeometry.ChernClass.Derived

open RingedSpace.ModuleDerived.Morphism

/- Lemma 42.46.7 (1): under any of the four stated representability or quasi-compactness
hypotheses, the Chern classes of the first object in the distinguished triangle are defined. -/

/- Lemma 42.46.7 (2): under any of the four stated representability or quasi-compactness
hypotheses, the Chern classes of the second object in the distinguished triangle are defined. -/

/- Lemma 42.46.7 (3): under any of the four stated representability or quasi-compactness
hypotheses, the Chern classes of the third object in the distinguished triangle are defined. -/

/- Lemma 42.46.7 (4): total Chern classes are multiplicative on the distinguished triangle,
so `c(T.obj₂) = c(T.obj₁) * c(T.obj₃)` in completed nonnegative Chow cohomology. -/

/- Lemma 42.46.7 (5): Chern characters are additive on the distinguished triangle,
so `ch(T.obj₂) = ch(T.obj₁) + ch(T.obj₃)`. -/

/- Lemma 42.46.7 (6): every degree-`p` Newton class is additive on the distinguished triangle,
so `P_p(T.obj₂) = P_p(T.obj₁) + P_p(T.obj₃)`. -/

end AlgebraicGeometry.ChernClass.Derived
