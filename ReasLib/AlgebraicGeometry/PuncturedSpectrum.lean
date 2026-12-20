/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Punctured spectra

The punctured spectrum is explicit open-subscheme data, not an existential
package. Its point constructor makes nonemptiness arguments reusable.
-/

@[expose] public section

open AlgebraicGeometry PrimeSpectrum IsLocalRing

noncomputable section

universe u

namespace AlgebraicGeometry.PuncturedSpectrum

variable (A : Type u) [CommRing A] [IsLocalRing A]

/-- The punctured spectrum of a local ring, the open complement of its closed point. -/
@[stacks 01IY "punctured spectrum"]
def puncturedOpen : (Spec (CommRingCat.of A)).Opens :=
  ⟨({closedPoint A} : Set (PrimeSpectrum A))ᶜ,
    (isClosed_singleton_closedPoint A).isOpen_compl⟩

/-- The punctured spectrum as an open subscheme. -/
@[stacks 01IY "punctured spectrum scheme"]
abbrev scheme : Scheme.{u} := (puncturedOpen A).toScheme

end AlgebraicGeometry.PuncturedSpectrum
