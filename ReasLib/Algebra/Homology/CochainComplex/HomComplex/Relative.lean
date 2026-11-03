/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Bounded
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.FiniteWindow
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise.FinitePresentation
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise.FiniteProjective
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise.Restriction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative finiteness and flatness of Hom complexes

For a bounded-above finite-projective source and a bounded-below target, each degree of the
enriched Hom complex is a finite product over a canonical support window.  This file records the
relative-flat and finite-presentation consequences independently of any derived-category model.
@stack 0E1U
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory

namespace CochainComplex.HomComplex

variable {A : Type v} [CommRing A]

/- Proof strategy: restrict the Hom complex degreewise to its finite support window; each factor
is a finite-projective dual of a restricted flat target, and finite products preserve flatness. -/

/- Proof strategy: specialize `isTermwiseFlatAlong` to `algebraMap R A` and unfold the two
algebra-specialized restriction predicates. -/

/- Proof strategy: use the finite support window and the finite-projective component API to
express each Hom degree as a finite presentation built from the target components. -/

end CochainComplex.HomComplex
