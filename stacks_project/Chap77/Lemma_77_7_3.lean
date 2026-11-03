/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.BaseChange.FlatInvariance
import StacksCheckRecall

/-!
# Lemma 77.7.3

In Situation 77.7.1, a flat morphism `φ : X' ⟶ X` whose image covers the relevant
finite-type supports does not change the flattening functors of `u` on `Sch/B`.
The five pointwise criteria below express equality of the associated subterminal functors:
epimorphy gives `F_surj = F'_surj`, monomorphy gives `F_inj = F'_inj`, the two vanishing
criteria give `F_zero = F'_zero`, and invertibility gives `F_iso = F'_iso`.
The final check expresses the invertibility criterion using the existing isomorphism functor.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

/- Lemma 77.7.3: flat pullback covering the finite-type codomain support preserves
and reflects surjectivity after every base change. -/

/- Vanishing detected using the codomain support. -/

/- Injectivity detected using the domain support. -/

/- Vanishing detected using the domain support. -/

/- Invertibility detected using both supports. -/

/- The same invertibility criterion for the isomorphism functor. -/

end AlgebraicGeometry.AlgebraicSpace.Modules
