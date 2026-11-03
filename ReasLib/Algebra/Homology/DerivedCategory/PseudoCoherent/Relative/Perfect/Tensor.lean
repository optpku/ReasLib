/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FinitePresentation
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.Perfect

/-!
# Relative perfectness and derived tensor products

This leaf contains the two tensor consequences of relative perfectness.  The tensor-stability
statement needs no flatness hypothesis on the algebra; flatness enters only when an absolutely
perfect `A`-complex is viewed as perfect relative to the base ring `R`.

@stack 0DHU
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace CategoryTheory.DerivedCategory

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/- Proof strategy: apply `isPerfectOver_iff`; a perfect object is pseudo-coherent, and a bounded
finite-projective representative restricts to a bounded termwise flat `R`-complex because `A` is
flat over `R`, giving finite Tor dimension. -/

/- Proof strategy: split relative perfectness with `isPerfectOver_iff`; use tensor stability of
pseudo-coherence when one factor is perfect, and compute the perfect factor by a bounded
finite-projective model to preserve the finite Tor bound of `M` over `R`. -/

/- Proof strategy: apply `hK.isPerfectOver`; finite presentation is retained only to match the
source hypotheses. -/

/- Proof strategy: apply `hK.tensor_isPerfectOver hM`; the finite-presentation instance is part of
the source specialization but is not needed by the reusable tensor theorem. -/

/- Proof strategy: transport `hK.tensor_isPerfectOver hM` across the canonical comparison between
`DerivedTensor.Right.obj K M` and `DerivedTensor.Bifunctor.obj K M`, then use
`IsPerfectOver.ofIso`. -/

end CategoryTheory.DerivedCategory

end
