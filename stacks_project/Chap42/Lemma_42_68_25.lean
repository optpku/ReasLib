/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Hom.Determinant
import StacksCheckRecall

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u v

namespace CategoryTheory.TwoPeriodicEndomorphism.Hom

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {K L : TwoPeriodicEndomorphism (ModuleCat.{v} R)}

/- Lemma 42.68.25: the periodic determinants of two acyclic finite-length complexes differ by
the finite-length determinant of the canonical boundary automorphism. -/

/- The in-particular clause identifies the periodic determinants when the two boundary
isomorphisms agree. -/

end CategoryTheory.TwoPeriodicEndomorphism.Hom
