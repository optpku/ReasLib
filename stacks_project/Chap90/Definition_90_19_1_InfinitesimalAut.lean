/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.InfinitesimalAutomorphisms
public import stacks_project.Chap90.Definition_90_7_3_ArtinianLocal

/-!
# Infinitesimal automorphisms in a category cofibered in groupoids

If `p : F ⥤ ArtinianLocalAlgCat Λ k` is cofibered in groupoids and `φ` lies over
`f : A' ⟶ A`, the group of infinitesimal automorphisms of `x'` over `x` is the
equalizer subgroup of fibre automorphisms of `x'` that become the identity after
composing with `φ`. This coincides with the kernel of the induced map
`Aut (x') →* Aut (x)` along a cocartesian lift.
-/

@[expose] public section

open CategoryTheory

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

open Fiber

variable {A' A : ArtinianLocalAlgCat Λ k} 

end CategoryTheory.Functor
