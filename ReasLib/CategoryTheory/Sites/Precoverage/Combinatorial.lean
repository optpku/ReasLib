/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Precoverage.Comparison

/-!
# Precoverages compared by combinatorial covering families

This leaf expresses the source-facing operation of replacing every cover in an
ambient precoverage by a combinatorially equivalent cover from a sub-precoverage.
It is independent of a chosen pretopology or coverage presentation.
-/

@[expose] public section

universe u v w

namespace CategoryTheory.Precoverage

variable {C : Type u} [Category.{v} C]

/-- Every cover of `K` can be replaced by a combinatorially equivalent cover
of `L`.  Families use the site-index universe, which suffices to present every
presieve on `C`. -/
def coversUpToCombinatorialEquivalence (K L : Precoverage C) : Prop :=
  K.coversUpTo L fun {_} 𝒰 𝒱 ↦
    SemiRepresentableFamily.Over.CombinatoriallyEquivalent 𝒰 𝒱

end CategoryTheory.Precoverage
