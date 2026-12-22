/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.H.Presentation
public import ReasLib.CategoryTheory.Sites.Over.Topos

/-!
# The big h site

The big h topology restricts to each slice over a scheme. The functors
between slices are `Over.map` and `Over.pullback`.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.H.Big

/-- The big h topology on the slice category of schemes over `S`. -/
abbrev site (S : Scheme.{u}) : GrothendieckTopology (CategoryTheory.Over S) :=
  Scheme.hPrecoverage.toGrothendieck.over S

end AlgebraicGeometry.Scheme.H.Big

end

end
