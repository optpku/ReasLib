/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.Derived.AdicConstructible
import StacksCheckRecall

/-!
# Proposition 61.29.7

On a Noetherian scheme, every constructible object of `D(X_proétale, Λ)` is
adic constructible.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.DerivedCategory
open CategoryTheory.Sheaf AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.ProetaleDerived

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme.ProEt

/- Proposition 61.29.7: on a Noetherian scheme, every constructible pro-étale derived object
with coefficients in a Noetherian ring is adic constructible. -/

end AlgebraicGeometry.Scheme.ProEt

end
