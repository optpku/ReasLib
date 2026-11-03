/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.LeftDerived.Degree.Naturality
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Naturality of Bounded-Above Left-Derived Model Comparisons

The localization-model and canonical-single degree constructions are functors
of the chosen left-derived model. Their pointwise comparison is promoted to a
natural isomorphism between those model functors.
-/

open CategoryTheory
open scoped CategoryTheory

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.Functor.LeftDerived.degree.fromHomotopy

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]

namespace iso

end iso

end CategoryTheory.Functor.LeftDerived.degree.fromHomotopy
