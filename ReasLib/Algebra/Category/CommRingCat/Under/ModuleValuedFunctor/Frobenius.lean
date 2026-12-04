/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.RightExact
public import ReasLib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Frobenius and change-of-rings tools

This module re-exports the characteristic lemma that vanishing of a natural
number in a ring is preserved by a ring homomorphism. For a prime `p`, this
transports the hypothesis for the Frobenius endomorphism to each algebra over
the base ring. The other imports expose exactness of restriction of scalars
and the semilinear tensor maps for module-valued functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ModuleValuedFunctor.Frobenius

variable (p : ℕ) [Fact p.Prime]

end ModuleValuedFunctor.Frobenius
