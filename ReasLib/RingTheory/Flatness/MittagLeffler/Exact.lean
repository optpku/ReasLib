/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.Algebra.Homology.ShortComplex.UniversallyExact
public import ReasLib.LinearAlgebra.TensorProduct.Pi.FinitePresentation
public import ReasLib.RingTheory.Flatness.MittagLeffler.TensorProduct

/-!
# Mittag-Leffler modules in exact sequences

This file records the three standard propagation directions for the Mittag-Leffler property in
short exact sequences.  The universally exact directions are kept separate from the finite-kernel
quotient direction because they use different hypotheses.
-/

@[expose] public section

universe u v

namespace Module.MittagLeffler

variable {R : Type u} [CommRing R]
variable {K M C : Type v}
variable [AddCommGroup K] [Module R K]
variable [AddCommGroup M] [Module R M]
variable [AddCommGroup C] [Module R C]

end Module.MittagLeffler

namespace CategoryTheory.ShortComplex

open CategoryTheory

variable {R : Type u} [CommRing R]
variable {S : ShortComplex (ModuleCat.{v} R)}

namespace UniversallyExact

end UniversallyExact

end CategoryTheory.ShortComplex
