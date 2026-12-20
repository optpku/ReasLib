/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Homotopies and Shifts of Cochain Complexes

Self-homotopies of a cochain map are identified with maps into the `(-1)`-shifted target.  The
nonempty set of homotopies between two fixed maps is recorded as a principal homogeneous space.
-/

@[expose] public section

open CategoryTheory

universe v u

variable {ι : Type*} {c : ComplexShape ι}
variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {K L : HomologicalComplex C c} {f g : K ⟶ L}

namespace Homotopy

/-- Transport both endpoints of a homotopy along equalities of morphisms. -/
def congrEquiv {f' g' : K ⟶ L} (hf : f = f') (hg : g = g') :
    Homotopy f g ≃ Homotopy f' g' :=
  Equiv.cast (congrArg₂ Homotopy hf hg)

/-- Self-homotopies of a morphism are equivalent to homotopies from zero to zero. -/
def selfEquivZero (f : K ⟶ L) :
    Homotopy f f ≃ Homotopy (0 : K ⟶ L) (0 : K ⟶ L) :=
  equivSubZero.trans (congrEquiv (sub_self f) rfl)

end Homotopy

namespace CochainComplex

namespace Homotopy

open HomComplex

noncomputable section

variable {A B : CochainComplex C ℤ}

end

end Homotopy

end CochainComplex
