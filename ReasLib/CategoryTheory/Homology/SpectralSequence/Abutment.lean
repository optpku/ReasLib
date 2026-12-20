/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Filtration.Exhaustive
public import ReasLib.CategoryTheory.Filtration.GradedPiece
public import ReasLib.CategoryTheory.Filtration.Complete
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Bounded

/-!
# Abutments of first-quadrant cohomological spectral sequences

This file records convergence to a graded target without choosing a filtered complex that
produces the spectral sequence.  An abutment consists of explicit limit stages and separated,
exhaustive filtrations whose graded pieces identify with the infinity page.
-/

@[expose] public section

noncomputable section

universe v u

namespace CategoryTheory

open Limits

namespace CohomologicalSpectralSequenceNat.Page.One

variable {C : Type u} [Category.{v} C] [Abelian C] {r₀ : ℤ}

end CohomologicalSpectralSequenceNat.Page.One

namespace CohomologicalSpectralSequenceNat

variable {C : Type u} [Category.{v} C] [Abelian C] {r₀ : ℤ}

/-- A first-quadrant cohomological spectral sequence is regular when every outgoing differential
from every bidegree vanishes on all sufficiently late pages. -/
@[stacks 012U "regular first-quadrant spectral sequence"]
def IsRegular (E : CohomologicalSpectralSequenceNat C r₀) : Prop :=
  ∀ pq : ℕ × ℕ, ∃ b : ℤ, ∀ ⦃r : ℤ⦄ (hr : r₀ ≤ r), b ≤ r →
    ∀ pq' : ℕ × ℕ, (E.page r hr).d pq pq' = 0

namespace AbutsAlong

variable {E : CohomologicalSpectralSequenceNat C r₀} {H : ℕ → C}
variable {F : ∀ n : ℕ, DecreasingFiltration (H n)}

end AbutsAlong

namespace AbutsTo

variable {E : CohomologicalSpectralSequenceNat C r₀} {H H' : ℕ → C}

end AbutsTo

namespace ConvergesAlong

variable {E : CohomologicalSpectralSequenceNat C r₀} {H : ℕ → C}
variable {F : ∀ n : ℕ, DecreasingFiltration (H n)}

end ConvergesAlong

namespace ConvergesTo

variable {E : CohomologicalSpectralSequenceNat C r₀} {H H' : ℕ → C}

end ConvergesTo

end CohomologicalSpectralSequenceNat

namespace E₂CohomologicalSpectralSequenceNat

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace AbutsAlong

variable {E : E₂CohomologicalSpectralSequenceNat C} {H : ℕ → C}
variable {F : ∀ n : ℕ, DecreasingFiltration (H n)}

end AbutsAlong

namespace AbutsTo

variable {E : E₂CohomologicalSpectralSequenceNat C} {H : ℕ → C}

end AbutsTo

namespace ConvergesAlong

variable {E : E₂CohomologicalSpectralSequenceNat C} {H : ℕ → C}
variable {F : ∀ n : ℕ, DecreasingFiltration (H n)}

end ConvergesAlong

namespace ConvergesTo

variable {E : E₂CohomologicalSpectralSequenceNat C} {H H' : ℕ → C}

end ConvergesTo

end E₂CohomologicalSpectralSequenceNat

end CategoryTheory
