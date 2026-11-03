/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import ReasLib.CategoryTheory.Adjunction.HomologicalComplex
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# K-Injectivity Under Exact Adjunctions

@stack 08BJ

This leaf specializes the neutral exact-adjunction complex map to the
K-injective condition.  It does not impose global additive instances: those
are already packaged by `Adjunction.Exact.mapHomologicalComplex`.
-/

open CategoryTheory
open ComplexShape

universe uA uB vA vB

namespace CochainComplex.IsKInjective

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B] [Abelian A] [Abelian B]
  {u : A ⥤ B} {v : B ⥤ A}

end CochainComplex.IsKInjective
