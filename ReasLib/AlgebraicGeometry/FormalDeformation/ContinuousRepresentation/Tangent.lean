/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.ContinuousRepresentation.DualNumber
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.LowDegree
public import ReasLib.AlgebraicGeometry.FormalDeformation.ContinuousRepresentation.RimSchlessinger
public import ReasLib.AlgebraicGeometry.FormalDeformation.RimSchlessinger.Schlessinger
public import ReasLib.AlgebraicGeometry.FormalDeformation.TangentSpace.At
public import ReasLib.RepresentationTheory.Homological.ContCohomology.FiniteDimensional
public import ReasLib.CategoryTheory.Fibered.Fiber.Isomorphism
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass

/-!
# Continuous representation deformations over the dual numbers

The framed dual-number extension defines a connecting class in continuous first cohomology.
Invariant endomorphisms act on the trivial lift by the maps `id + εψ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Functor
open CategoryTheory.Action.ModuleCat
open CategoryTheory.Action.ModuleCat.DiscreteModuleCat
open scoped DualNumber ChangeOfRings

universe u

namespace ContinuousRep

variable (Γ Λ k : Type u) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k] [Module.Finite Λ k]
variable {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

-- Module visibility justification: private extension constructions occur in the body of
-- the public connecting class, so Lean must retain their implementations on export.
set_option backward.privateInPublic true

-- Module visibility justification: the public connecting class uses private constructions
-- of its framed extension; their implementation names are excluded from the public API.

set_option backward.privateInPublic false

end ContinuousRep
