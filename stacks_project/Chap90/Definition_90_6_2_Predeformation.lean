/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation

/-!
# Predeformation categories over `ArtinianLocalAlgCat`

A predeformation category is a category cofibered in groupoids over `C_Λ` whose
fibre over the residue field `k` is equivalent to a point: it is nonempty and
has a unique morphism between any two objects.
-/

@[expose] public section

open CategoryTheory

universe u v w

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

#check (ArtinianLocalAlgCat.residue Λ k : ArtinianLocalAlgCat Λ k)

variable {Λ k}
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

variable {G : Type v} [Category.{w} G]

end CategoryTheory.Functor
