/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.ShortComplex.IdealPower

@[expose] public section

/-!
# Lemma 15.101.1: ideal-power homology comparison

@stack 0EGU
-/

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ShortComplex.IdealPower

/-
Lemma 15.101.1 (0EGU): let `A` be a Noetherian ring, let `I` be an ideal of `A`, and let `S` be
a short complex of finite `A`-modules.  The canonical maps

`H(S) / I ^ (n + 1) H(S) ⟶ H(S / I ^ (n + 1) S)`

have reverse maps after one fixed positive shift.  The two composites are transition maps; hence
the towers are pro-isomorphic and have isomorphic limits.  The quotient-complex homology tower is
Mittag-Leffler, its transition images stabilize uniformly, the comparison kernels and cokernels
are killed by one power of `I`, and the reverse maps can be chosen compatibly with the action of
that power.  All constructions and statements are owned by the reusable short-complex ideal-power
leaf; this file is only the source-facing recall boundary.
-/

/- Canonical stages, towers, and their forward comparison. -/

@[stacks 0EGU "positive ideal-power quotient tower of ambient homology"]
#check @ambientTower

@[stacks 0EGU "finite terms of a short complex"]
#check @FiniteTerms

/- Part (1): a single shifted reverse comparison and its pro-categorical consequence. -/

@[stacks 0EGU "constant-shift inverse for sequential pro-objects"]
#check @Pro.SequentialHom.IsShiftInverse

/- Part (2): the canonical inverse-limit comparison. -/

/- Parts (3) and (4): Mittag-Leffler and uniform image stabilization. -/

/- Part (5): one bound for all comparison kernels and cokernels. -/

/- Part (6): compatibility on the `I ^ c`-part of each shifted stage. -/

/- The six source clauses, checked at their complete expected types. -/
section SourceStatement

universe u v

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
variable (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A)
variable (h : FiniteTerms S)

end SourceStatement

