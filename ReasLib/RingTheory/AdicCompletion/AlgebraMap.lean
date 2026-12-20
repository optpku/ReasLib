/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Adic completion along an algebra map

This leaf constructs the map from the `I`-adic completion of a base ring to
the completion of an algebra along the extended ideal.  Unlike
`AdicCompletion.mapLocal`, the target need not be local.
-/

noncomputable section

universe u v

namespace AdicCompletion

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- The extension of the ideal defining a completion along an algebra map. -/
@[stacks 0CAR "extended ideal of a completion map"]
def extensionIdeal (I : Ideal R) : Ideal S :=
  I.map (algebraMap R S)

/-- The finite quotient map used to construct the completion map along an algebra map. -/
noncomputable def extensionQuotientMap (I : Ideal R) (n : ℕ) :
    AdicCompletion I R →+* S ⧸ (extensionIdeal (S := S) I) ^ n :=
  (Ideal.quotientMap ((extensionIdeal (S := S) I) ^ n) (algebraMap R S)
      ((Ideal.pow_right_mono
          (Ideal.le_comap_map :
            I ≤ Ideal.comap (algebraMap R S) (extensionIdeal (S := S) I))
          n).trans
        (Ideal.le_comap_pow (algebraMap R S) n))).comp
    (AdicCompletion.evalₐ I n)

end AdicCompletion
