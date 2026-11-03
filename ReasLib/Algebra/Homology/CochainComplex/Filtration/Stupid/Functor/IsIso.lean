/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.Stupid.Functor

/-!
# Isomorphism transport for the stupid-filtration functor

An isomorphism of cochain complexes induces an isomorphism of their stupidly
filtered complexes, degree by degree and as a bundled filtered morphism.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.CochainComplex.Stupid

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {K L : CochainComplex A ℤ}

variable (f : K ⟶ L) [IsIso f]

end CategoryTheory.CochainComplex.Stupid
