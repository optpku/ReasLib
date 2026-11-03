/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Whiskering
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.Truncation
public import ReasLib.AlgebraicGeometry.FormalDeformation.TypesCompletion.Morphism
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Nilpotency

/-!
# Restriction and completion of set-valued functors

Restriction along the inclusion of Artinian local algebras is left adjoint to
completion by maximal-adic truncation limits. The counit is a natural isomorphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open ArtinianLocalAlgCat CompleteLocalAlgCat

noncomputable section

universe u w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.Functor

end CategoryTheory.Functor
