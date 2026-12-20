/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.Unramified.Locus

/-!
# Ramification loci of extensions of number fields

This file defines the relative discriminant and the complementary opens of the different and
discriminant, and records their pointwise ramification characterizations.
-/

@[expose] public section

open AlgebraicGeometry
open scoped NumberField

noncomputable section

universe u

namespace NumberField.Ramification

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- The relative discriminant ideal is the relative norm of the different. -/
noncomputable def discriminantIdeal : Ideal (𝓞 K) :=
  Ideal.relNorm (𝓞 K) (differentIdeal (𝓞 K) (𝓞 L))

/-- The open complement of the zero locus of the different in `Spec(𝓞 L)`. -/
def differentOpen : (Spec (.of (𝓞 L))).Opens :=
  ⟨(PrimeSpectrum.zeroLocus (differentIdeal (𝓞 K) (𝓞 L)).carrier)ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩

/-- The open complement of the zero locus of the relative discriminant in `Spec(𝓞 K)`. -/
def discriminantOpen : (Spec (.of (𝓞 K))).Opens :=
  ⟨(PrimeSpectrum.zeroLocus (discriminantIdeal K L).carrier)ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩

end NumberField.Ramification
