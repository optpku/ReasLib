/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FinitePresentation
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.Perfect
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.PseudoCoherent
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Pushout
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.TorAmplitude
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative perfectness under scalar extension

@stack 0DHW

This leaf combines pseudo-coherence and finite Tor dimension to show that relative perfectness is
preserved around a flat pushout square. The tensor-product theorem is the standard source-facing
specialization. Finite presentation is not needed for either result.
The four rings remain in one universe because `IsPerfectOver` currently fixes its base and algebra
to the same standard derived-category universe; a cross-universe API requires a separate lift
comparison rather than an extra mathematical assumption here.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct Algebra.TensorProduct.Right

universe u

namespace CategoryTheory.DerivedCategory

/- Proof strategy: use `isPerfectOver_iff`; scalar extension preserves pseudo-coherence, while the
given isomorphism identifies restriction to `R'` with scalar extension of the restricted
finite-Tor-dimensional `R`-object.  Apply the scalar-extension Tor-dimension theorem and transport
both components across `e`. -/

/- Proof strategy: obtain the canonical pushout route isomorphism from
`ModuleCat.DerivedExtension.Pushout`, using flatness of `A` to compute the comparison, and apply
`IsPerfectOver.baseChangeOfIso`. -/

/- Proof strategy: instantiate `IsPerfectOver.baseChange` with the canonical tensor-product
pushout square and the right-factor algebra structure on `A ⊗[R] R'`. -/

/- Proof strategy: apply `hK.tensorBaseChange`; finite presentation is retained solely for the
source-faithful specialization. -/

end CategoryTheory.DerivedCategory
