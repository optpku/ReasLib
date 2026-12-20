/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Noetherian adic completions

The general owner is the local criterion `IsAdicComplete.isNoetherianRing`: completeness along a
finitely generated ideal and Noetherianity of the quotient imply Noetherianity of the ring.  The
adic-completion declarations specialize this criterion and expose the canonical quotient
comparison and typeclass instance used by downstream completion arguments.
-/

@[expose] public section

universe u

namespace IsAdicComplete

end IsAdicComplete

namespace AdicCompletion

variable {R : Type u} [CommRing R]

/-- The quotient of an adic completion by the extended defining ideal is canonically the
original quotient, as an `R`-algebra. -/
@[stacks 05GH "quotient comparison"]
noncomputable def quotientExtensionEquiv (I : Ideal R) (hI : I.FG) :
    (AdicCompletion I R ⧸ I.map (algebraMap R (AdicCompletion I R))) ≃ₐ[R] R ⧸ I :=
  (Ideal.quotientEquivAlgOfEq R (AdicCompletion.ker_evalOneₐ_eq_map I hI).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective
      (f := AdicCompletion.evalOneₐ I) (AdicCompletion.evalOneₐ_surjective I))

end AdicCompletion

variable {R : Type u} [CommRing R]

