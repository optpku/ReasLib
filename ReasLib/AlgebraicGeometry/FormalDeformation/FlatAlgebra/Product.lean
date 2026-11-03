/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra.AdicCompletion
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic

/-!
# Equibased products of algebra deformation categories

Families of deformations with a common Artinian local base have factor
projections, pairing, and factorwise transport by based functors.
-/

@[expose] public section

open CategoryTheory Functor
open scoped BasedFunctor

universe u

noncomputable section

namespace FlatAlgebraCat

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {ι : Type u}

variable {R : ι → Type u} [∀ i, CommRing (R i)] [∀ i, Algebra k (R i)]

end FlatAlgebraCat

end
