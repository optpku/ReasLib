/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.TangentSpace
public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber.Derivation
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Reindex.Functor

/-!
# The canonical tangent vector associated to a derivation

Pushing a residue-fibre object forward along the dual-number morphism associated to a
derivation determines a tangent vector independent of the residue-fibre representative.
-/

@[expose] public section

open CategoryTheory ArtinianLocalAlgCat

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor.tangentSpace

end CategoryTheory.Functor.tangentSpace
