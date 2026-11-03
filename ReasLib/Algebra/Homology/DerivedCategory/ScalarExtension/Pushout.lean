/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Pushout
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Model
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise.Restriction
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Pushout.Comparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relatively flat models under pushout base change

@stack 0E1U

For a pushout square with flat left edge, a bounded-above complex that is termwise flat over the
base ring computes derived extension along the opposite edge.  This is the change-of-rings bridge
between relative flat models and the ordinary scalar-extension complex.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace CategoryTheory.ModuleCat.Pushout.DerivedExtension

variable {R A R' A' : Type u}
variable [CommRing R] [CommRing A] [CommRing R'] [CommRing A']
variable [Algebra R A] [Algebra R R'] [Algebra R A'] [Algebra A A'] [Algebra R' A']
variable [IsScalarTower R A A'] [IsScalarTower R R' A']
variable [hpush : Algebra.IsPushout R R' A A']

include hpush

variable [Module.Flat R A]

end CategoryTheory.ModuleCat.Pushout.DerivedExtension
