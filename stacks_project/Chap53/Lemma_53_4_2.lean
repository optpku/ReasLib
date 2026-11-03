/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.CohenMacaulay

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.RingedSpace.ModuleDerived
open AlgebraicGeometry.Scheme
open Scheme.DerivedQCoh
open ProperDualizingComplex
open scoped DerivedExt

noncomputable section

universe u

section

variable {k : Type u} [Field k] {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
  [Scheme.CohenMacaulay X] [EquidimensionalSpace X]
variable (h_dimension : topologicalKrullDim X = 1)
variable [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
  (H : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace))
variable (i : ℤ) (K : DerivedQCoh X)

/- Lemma 53.4.2 (1) -/

/- Lemma 53.4.2 (2) -/

/- Lemma 53.4.2 (3) -/

/- Lemma 53.4.2 (4) -/

/- Lemma 53.4.2 (5) -/

variable {K L : DerivedQCoh X} (a : K ⟶ L)

/- Lemma 53.4.2 (6) -/

variable (n : ℤ) (KShift : DerivedQCoh X)

/- Lemma 53.4.2 (7) -/

variable (F : QCoh X)

/- Lemma 53.4.2 (8) -/

variable {F G : QCoh X} (moduleMap : F ⟶ G)

/- Lemma 53.4.2 (9) -/

end
