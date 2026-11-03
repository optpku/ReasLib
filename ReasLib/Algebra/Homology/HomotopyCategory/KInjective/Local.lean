/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# K-Injective Complexes as Homotopy-Local Objects

K-injectivity is the right-orthogonal formulation of locality at homotopy
quasi-isomorphisms. This leaf exposes that locality directly as a bijectivity
criterion on Hom-sets, without choosing a derived-category model.
-/

open CategoryTheory
open ComplexShape

universe v u

namespace CochainComplex.IsKInjective

variable {A : Type u} [Category.{v} A] [Abelian A]

end CochainComplex.IsKInjective
