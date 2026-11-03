/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.TensorProduct.Basic
public import ReasLib.RingTheory.Completion.DiscreteValuationRing
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite extensions of the fraction field of a completed DVR

Finite separable extensions of the fraction field of a completed discrete valuation ring descend
to finite separable extensions of the original fraction field.

@stack 09EJ
-/

@[expose] public section

noncomputable section

open IsLocalRing
open scoped TensorProduct

universe u

namespace DVR.Completion

-- Proof strategy: choose a primitive element of the finite separable extension `M / Khat` and
-- approximate its monic minimal polynomial by one over `FractionRing A`, after clearing
-- denominators into `A`.  Apply `IsCompleteLocalRing.existsRoot_of_smallPerturbation` to retain a
-- nearby simple root that still generates `M` over `Khat`.  Let `L` be the corresponding simple
-- extension over `FractionRing A`; equality of minimal-polynomial degrees gives finite
-- dimensionality and reflects separability along the injective completion map.  Finally use the
-- canonical tensor-product lift `Khat ⊗[FractionRing A] L →ₐ[Khat] M`; the generator proves
-- surjectivity and the matching finite dimensions prove injectivity, yielding `AlgEquiv.ofBijective`.

end DVR.Completion
