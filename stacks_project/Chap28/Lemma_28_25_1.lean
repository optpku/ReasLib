/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.Sections
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {A : Type u} [CommRing A]

/- Lemma 28.25.1 (1): the canonical comparison from the ideal-power Hom colimit to sections on
the ideal complement is injective. -/

/- Lemma 28.25.1 (2): under the elementwise annihilator condition, the canonical comparison from
the ideal-power Hom colimit to sections on the ideal complement is an isomorphism. -/

/- Lemma 28.25.1 (3): for the quotients by the corresponding ideal-power annihilated
submodules, the canonical Hom-colimit comparison is an isomorphism. -/

end AlgebraicGeometry.Scheme.Modules
