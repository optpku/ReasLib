/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.LeftDerived.Degree.Naturality
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of homological degrees of bounded-above left-derived models

The homological degree `n` is the cohomological degree `-n`.  This leaf exposes that common
indexing convention directly, so callers do not have to repeat integer coercions and negation.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.Functor.LeftDerived.homologicalDegree

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]

end CategoryTheory.Functor.LeftDerived.homologicalDegree
