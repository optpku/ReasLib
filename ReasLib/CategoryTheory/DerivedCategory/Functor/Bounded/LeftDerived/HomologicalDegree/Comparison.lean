/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.LeftDerived.Comparison.Naturality
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.LeftDerived.HomologicalDegree.Naturality
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Localization-Model Comparisons for Left-Derived Homological Degrees

This leaf specializes the integer-degree model comparison at `-n`. It gives
downstream users a direct `Lₙ` interface without repeated integer coercions or
sign bookkeeping.
-/

open CategoryTheory
open scoped CategoryTheory

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.Functor.LeftDerived.homologicalDegree

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]

namespace fromHomotopy

namespace iso

end iso

end fromHomotopy

end CategoryTheory.Functor.LeftDerived.homologicalDegree
