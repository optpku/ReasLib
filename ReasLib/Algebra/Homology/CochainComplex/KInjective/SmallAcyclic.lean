/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.SmallAcyclic.Bounds
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Detecting K-Injective Complexes on Small Acyclic Sources

In a locally small, well-powered abelian category with exact filtered colimits, a uniform
supply of small acyclic subcomplexes reduces K-injectivity of a termwise injective complex
to vanishing against the corresponding bounded-above test complexes.  The intermediate
API separates test-family vanishing, chain-level null-homotopy, and the canonical right-orthogonal
characterization of K-injectivity.
-/

open CategoryTheory
open ComplexShape

universe z w v u

namespace CochainComplex.SmallAcyclic

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Vanishing in the homotopy category against all bounded-above acyclic complexes controlled
by `kappa`. -/
@[stacks 079L "small acyclic test vanishing"]
def HomotopyVanishing (kappa : Cardinal.{z})
    (I : CochainComplex A ℤ) : Prop :=
  ∀ (M : CochainComplex A ℤ) (_ : BoundedBy kappa M)
    (f : (HomotopyCategory.quotient A (up ℤ)).obj M ⟶
      (HomotopyCategory.quotient A (up ℤ)).obj I), f = 0

namespace HomotopyVanishing

variable {kappa : Cardinal.{z}} {I : CochainComplex A ℤ}

end HomotopyVanishing
end CochainComplex.SmallAcyclic

namespace CochainComplex.IsKInjective

variable {A : Type u} [Category.{v} A] [Abelian A]

end CochainComplex.IsKInjective
