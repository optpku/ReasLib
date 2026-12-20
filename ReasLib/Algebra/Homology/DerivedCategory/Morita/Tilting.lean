/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.CategoryTheory.Pretriangulated.Functor.RLinearEquivalence
public import ReasLib.CategoryTheory.Pretriangulated.Generation.Orthogonal
public import ReasLib.CategoryTheory.Pretriangulated.Tilting

/-!
# Tilting Objects for Derived Categories of Modules

This file packages the intrinsic ordinary-algebra form of the derived Morita criterion.  The
tilting predicate is independent of any chosen equivalence or bimodule realization, so its four
constituent conditions can be reused separately.
-/

@[expose] public section

noncomputable section

universe uR uA uB

open CategoryTheory
open CategoryTheory.Pretriangulated
open scoped ModuleCat.Algebra

namespace DerivedCategory.Morita

variable {R : Type uR} [CommRing R]

/-- A tilting object for the `R`-algebra `A` in `D(B)` is a compact weak generator with no
nonzero self-extensions and with degree-zero endomorphism algebra `A`. -/
@[stacks 09SC "tilting object for ordinary derived Morita theory"]
abbrev IsTiltingFor (R : Type uR) [CommRing R]
    (A : Type uA) [Ring A] [Algebra R A]
    {B : Type uB} [Ring B] [Algebra R B]
    (P : DerivedCategory (ModuleCat (Bᵐᵒᵖ))) : Prop :=
  CategoryTheory.IsTiltingFor (R := R) (E := A) P

end DerivedCategory.Morita
