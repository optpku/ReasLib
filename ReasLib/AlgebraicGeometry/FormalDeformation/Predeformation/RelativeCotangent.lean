/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.RelativeCotangent
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.ProrepresentableTangent

/-!
# Relative cotangent duals of prorepresentable tangent spaces

The tangent space of restricted coyoneda pairs canonically with the relative
cotangent quotient of the representing complete local algebra. The pairing is
bijective for a separable residue extension, in particular in the classical case.
-/

@[expose] public section

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

noncomputable section

namespace CategoryTheory.Functor.IsPredeformationFunctor

open CompleteLocalAlgCat

end CategoryTheory.Functor.IsPredeformationFunctor

end
