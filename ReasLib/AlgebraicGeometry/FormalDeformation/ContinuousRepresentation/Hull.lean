/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.ContinuousRepresentation.Tangent
public import ReasLib.AlgebraicGeometry.FormalDeformation.Prorepresentable
public import ReasLib.AlgebraicGeometry.FormalDeformation.SmoothFunctor
public import ReasLib.CategoryTheory.Cofibered.FiberIsoClass

/-!
# Hulls and prorepresentability of continuous representation deformations

The functor of isomorphism classes of deformations of a finite-dimensional continuous
representation of a topologically finitely generated group has a hull over a classical base.
It is prorepresentable when the invariant endomorphism space has dimension one.
-/

@[expose] public section

open CategoryTheory Functor

noncomputable section

universe u

namespace ContinuousRep

variable (Γ Λ k : Type u) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k] [Module.Finite Λ k]
variable {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

end ContinuousRep
