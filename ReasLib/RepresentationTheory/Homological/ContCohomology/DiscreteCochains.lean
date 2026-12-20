/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.Definition

/-!
# Continuous linear actions on discrete modules

In a discrete module over a discrete topological ring, the linear map given by
the action of any fixed group element is continuous because the carrier has the
discrete topology. The definition `actionContinuousLinearMap` packages that
action as a continuous linear endomorphism for use with continuous cochains.
-/

@[expose] public section

universe u v

open CategoryTheory

namespace CategoryTheory.Action.ModuleCat.DiscreteModuleCat

section Representation

variable {R : Type u} {G : Type v} [Ring R] [Group G]
variable [TopologicalSpace R] [DiscreteTopology R]
variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Each group element acts by a continuous linear map on the discrete module carrier. -/
noncomputable def actionContinuousLinearMap (X : DiscreteModuleCat R G) (g : G) :
    -- Local instance justification (defeq pin): the continuous linear map uses the discrete carrier topology.
    letI : TopologicalSpace X.obj.V := ⊥
    X.obj.V →L[R] X.obj.V :=
  -- Local instance justification (defeq pin): the map must have the discrete topology fixed in its codomain.
  letI : TopologicalSpace X.obj.V := ⊥
  -- Local instance justification (proof-local temporary data): continuity of the original linear map follows from the discrete domain.
  letI : DiscreteTopology X.obj.V := ⟨rfl⟩
  { toLinearMap := _root_.ModuleCat.Hom.hom (A := X.obj.V) (B := X.obj.V) (X.obj.ρ g).asHom
    cont := continuous_of_discreteTopology }

end Representation

end CategoryTheory.Action.ModuleCat.DiscreteModuleCat
