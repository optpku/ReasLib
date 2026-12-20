/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.EqualizerSheafCondition
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver

/-!
# Sheaves on the big fpqc site

For a base scheme `S`, `isFpqcSheaf S F` says that the set-valued presheaf
`F` on schemes over `S` satisfies the sheaf condition for the induced fpqc
topology. Compatible sections over an fpqc covering family glue uniquely to a
section over the covered scheme.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry

/-- A presheaf on schemes over a base scheme is a sheaf for the fpqc topology. -/
abbrev isFpqcSheaf (S : Scheme.{u}) (F : (CategoryTheory.Over S)ᵒᵖ ⥤ Type v) : Prop :=
  Presheaf.IsSheaf (Scheme.fpqcTopology.over S) F

end AlgebraicGeometry
