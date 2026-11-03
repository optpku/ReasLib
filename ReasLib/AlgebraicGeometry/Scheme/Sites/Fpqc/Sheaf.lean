/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.EqualizerSheafCondition
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry

/-- A presheaf on schemes over a base scheme is a sheaf for the fpqc topology. -/
abbrev isFpqcSheaf (S : Scheme.{u}) (F : (CategoryTheory.Over S)ᵒᵖ ⥤ Type v) : Prop :=
  Presheaf.IsSheaf (Scheme.fpqcTopology.over S) F

end AlgebraicGeometry
