/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Fixed
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal.Derived.Postnikov
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Tower.Functor.Forget

/-!
# Functorial Brutal Postnikov Towers

This leaf owns the brutal Postnikov-tower functor, its finite restrictions,
and their basic object, morphism, and forgetful computations.
-/

@[expose] public section

open CategoryTheory.Pretriangulated
open DerivedCategory

noncomputable section

universe w v u

namespace CategoryTheory.CochainComplex.Brutal.Derived.Postnikov

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

namespace Finite

end Finite

end CategoryTheory.CochainComplex.Brutal.Derived.Postnikov
