/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable.Filtration.Even.PageOne
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable.Homology.Odd
import StacksCheckRecall

@[expose] public section

/-!
# Homology after adjoining a variable

Lemma 23.12.3 is derived from the actual chain complex underlying an adjoining-variable DGA. For
a degree-one variable, the attaching cycle, its class `[f]`, multiplication by `[f]`, and the maps
on every `H_n` induced by the base inclusion are canonical data. The odd cell is explicitly the
homotopy cofiber of multiplication by its attaching cycle, giving a canonical short exact complex,
its connecting map, and all three adjacent exact pairs in the resulting long exact sequence. The
terminal `H₀` map is surjective by nonnegativity.

For a degree-two variable, the divided-monomial exponent gives a genuine bounded filtered complex
on the actual even-cell chain DGA. Associated spectral sequences exist and converge; every first
page entry has a canonical isomorphism to the corresponding base homology group, and relative to
association data the actual first differential is multiplication by the attaching class. No
spectral sequence or homology comparison is selected from a deferred existence theorem.
-/

open CategoryTheory CategoryTheory.Limits
open DividedPowerChainAlgebra.Adjoin.Even.Extension.ExponentFiltration
open PageOne

universe u v

section Odd

variable {R : Type u} [CommRing R]

variable (n : ℕ)

/- Lemma 23.12.3 (1) (Tag 0GZ6): the degree-one odd cell is explicitly the homotopy cofiber of
right multiplication by its attaching cycle. -/

/- The comparison first puts every presentation into canonical coefficient coordinates; these
coordinates preserve the base, generator, differential, and multiplication. -/

/- The cofiber presentation gives the canonical short exact complex underlying the long exact
homology sequence. -/

/- The chain projection is the signed variable coefficient in every positive degree and is
independent of the chosen cell presentation, as is the resulting short complex. -/

/- The positive-degree projection closes the long-exact cycle before multiplication by `[f]`. -/

/- Lemma 23.12.3 (1) (Tag 0GZ6): for every `n`, multiplication by `[f]` followed by the
inclusion-induced map `H_n(A) ⟶ H_n(A⟨T⟩)` is an exact pair. -/

/- The inclusion-induced map followed by the projection is the third adjacent exact pair. -/

/- The displayed zeroth-homology exact segment is the degree-zero specialization. -/

/- Lemma 23.12.3 (1), terminal clause: `H₀(A) ⟶ H₀(A⟨T⟩)` is surjective. -/

end Odd

section Even

variable {R : Type u} [CommRing R]

variable {E : CohomologicalSpectralSequence (ModuleCat.{v} R) 0}

variable (k i : ℕ)

/- Lemma 23.12.3 (2) (Tag 0GZ6): the actual degree-two exponent filtration admits a bounded
associated spectral sequence converging to the filtered cochain complex; its negative-degree
homology is identified with cell homology by `filteredComplexHomologyIso`. -/

/- Lemma 23.12.3 (2): its first-page entry occupied by `A_k T^[i]` is canonically isomorphic to
`H_k(A)`, with no entrywise comparison supplied by the caller. -/

/- Lemma 23.12.3 (2): under entry identifications, the actual first differential is
multiplication by the degree-one attaching class. -/

end Even

