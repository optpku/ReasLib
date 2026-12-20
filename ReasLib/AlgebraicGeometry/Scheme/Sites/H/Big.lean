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
# Big h sheaf functors

This leaf packages the slice-site functors associated with a morphism of
schemes on the big h topology.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.H.Big

variable {S T : Scheme.{u}}

/-- The big h topology on the slice category of schemes over `S`. -/
abbrev site (S : Scheme.{u}) : GrothendieckTopology (CategoryTheory.Over S) :=
  Scheme.hPrecoverage.toGrothendieck.over S

/-- Postcomposition on the big h slice categories. -/
abbrev map (f : T ⟶ S) : CategoryTheory.Over T ⥤ CategoryTheory.Over S :=
  CategoryTheory.Over.map f

/-- Pullback on the big h slice categories. -/
abbrev pullback (f : T ⟶ S) : CategoryTheory.Over S ⥤ CategoryTheory.Over T :=
  CategoryTheory.Over.pullback f

end AlgebraicGeometry.Scheme.H.Big

end

end
