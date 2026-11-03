/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Equiv.Defs
public import ReasLib.AlgebraicGeometry.FormalDeformation.InfinitesimalAutomorphisms.TangentSpace
public import ReasLib.AlgebraicGeometry.FormalDeformation.InfinitesimalAutomorphisms.Comparison

/-!
# The k-module structure on infinitesimal automorphisms

If `p : F ⥤ ArtinianLocalAlgCat Λ k` is cofibered in groupoids and satisfies
(RS), then `infinitesimalAutomorphismsAt p x0 x0' φ` is canonically identified
with `idTangentSpace p (fiberInclusion.obj x0)` and therefore carries the
natural `k`-vector space structure, with addition given by
composition of automorphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory hiding Linear
open ArtinianLocalAlgCat

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

open Fiber Chosen

end CategoryTheory.Functor
