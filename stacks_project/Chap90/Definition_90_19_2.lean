/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.InfinitesimalAutomorphisms
import StacksCheckRecall

/-!
# Infinitesimal automorphisms of a residue-fibre object

The group `Inf_x0(F)` of infinitesimal automorphisms of an object `x0` in the residue fibre
of a category cofibered in groupoids over `C_Λ`.
-/

@[expose] public section

open CategoryTheory ArtinianLocalAlgCat

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

open Fiber

/- Definition 90.19.2. Let `p : F ⥤ ArtinianLocalAlgCat Λ k` be a category cofibered in
groupoids, and let `x0` be an object of the residue fibre `p.Fiber (residue Λ k)`. After a
choice of pushforward `φ` of `x0` along `residueToDualNumber`, there is a unique retraction
of `φ` over `dualNumberToResidue` whose composite is the identity on `x0`. The group of
infinitesimal automorphisms of `x0` is the relative group
`infinitesimalAut p (dualNumberToResidue Λ k) (retraction p φ)`. -/

end CategoryTheory.Functor
