/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.LinearAlgebra.UniversallyInjective
public import ReasLib.RingTheory.Coherent.Basic
public import ReasLib.RingTheory.Flatness.MittagLeffler
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import ReasLib.Algebra.Homology.ShortComplex.UniversallyExact
import Mathlib.LinearAlgebra.TensorProduct.Pi
import ReasLib.RingTheory.Flatness.MittagLeffler.Properties

/-!
# Adic completions of free modules of arbitrary rank

This leaf owns the canonical comparison from the completion of a direct sum to the corresponding
product.  It also records universal injectivity over a complete Noetherian ring and flatness of the
completed direct sum over an arbitrary Noetherian ring.

@stack 05BC
@stack 06LE
-/

@[expose] public section

open scoped DirectSum

noncomputable section

universe u v

namespace AdicCompletion

variable {R : Type u} [CommRing R]

/-- The canonical map from the `I`-adic completion of `⨁ a : A, R` to `A → R` when
`R` is `I`-adically complete. -/
@[stacks 05BC "Lemma 15.27.1"]
noncomputable abbrev directSumToPi (I : Ideal R) [IsAdicComplete I R] (A : Type v) :
    AdicCompletion I (⨁ _ : A, R) →ₗ[R] A → R :=
  ((LinearEquiv.piCongrRight fun _ : A ↦ (ofLinearEquiv I R).symm).toLinearMap).comp
    (((pi I (fun _ : A ↦ R)).restrictScalars R).comp
      ((map I (DirectSum.coeFnLinearMap R)).restrictScalars R))

end AdicCompletion

namespace Module.Flat

variable {R : Type u} [CommRing R]

end Module.Flat

namespace Module.MittagLeffler

variable {R : Type u} [CommRing R]

end Module.MittagLeffler
