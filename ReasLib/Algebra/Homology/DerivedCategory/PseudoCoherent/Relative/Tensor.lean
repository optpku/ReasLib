/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.Derived
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.RingTheory.RingHom.PseudoCoherent.Basic
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative pseudo-coherence under scalar extension

This leaf owns preservation of relative pseudo-coherence under derived extension along a
pseudo-coherent ring map, together with its flat degree-zero specialization.

@stack 067B
@stack 067C
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace CategoryTheory.DerivedCategory.IsMPseudoCoherentRelativeTo

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
variable [Algebra.FiniteType R A] [(algebraMap A B).IsPseudoCoherentRingMap]

end CategoryTheory.DerivedCategory.IsMPseudoCoherentRelativeTo

namespace CategoryTheory.DerivedCategory.IsPseudoCoherentRelativeTo

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
variable [Algebra.FiniteType R A] [(algebraMap A B).IsPseudoCoherentRingMap]

end CategoryTheory.DerivedCategory.IsPseudoCoherentRelativeTo

namespace CategoryTheory.ModuleCat.IsMPseudoCoherentRelativeTo

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
variable [Algebra.FiniteType R A] [(algebraMap A B).IsPseudoCoherentRingMap]

end CategoryTheory.ModuleCat.IsMPseudoCoherentRelativeTo

namespace CategoryTheory.ModuleCat.IsPseudoCoherentRelativeTo

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
variable [Algebra.FiniteType R A] [(algebraMap A B).IsPseudoCoherentRingMap]

end CategoryTheory.ModuleCat.IsPseudoCoherentRelativeTo
