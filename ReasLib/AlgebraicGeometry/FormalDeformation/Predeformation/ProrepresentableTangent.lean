/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.Module.TransferInstance
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.Derivation
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.DerivationRestriction
public import ReasLib.AlgebraicGeometry.FormalDeformation.Prorepresentable
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.TangentSpace

/-!
# Tangent spaces of prorepresentable functors

The tangent space of restricted coyoneda identifies with the vector space of
residue-valued derivations of its representing complete local algebra.
-/

@[expose] public section

open CategoryTheory
open CompleteLocalAlgCat

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

noncomputable section

namespace CategoryTheory.Functor.IsPredeformationFunctor

end CategoryTheory.Functor.IsPredeformationFunctor

namespace CompleteLocalAlgCat

end CompleteLocalAlgCat
