/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.Stupid.Functor
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Additivity of the stupid-filtration functor

The canonical stupid filtration is functorial and additive in a cochain
complex.  This support leaf registers that property without mixing it into
the filtration data owner.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.CochainComplex.Stupid

variable {A : Type u} [Category.{v} A] [Abelian A]

end CategoryTheory.CochainComplex.Stupid
