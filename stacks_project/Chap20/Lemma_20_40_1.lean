/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections
public import stacks_project.Chap20.«20_40_0_1»
public import ReasLib.Topology.Opens.Instances

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open ComplexShape
open AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}} {ι : Type u} [Finite ι]

-- Proof sketch: choose a functorial K-injective resolution of complexes of `𝒪_X`-
-- modules. Apply `20.40.0.1` to the chosen K-injective resolution, use the finite-cover
-- acyclicity of injective terms to see that this Čech map computes derived global sections, and
-- descend the resulting comparison along the quasi-isomorphism from the original complex to its
-- resolution. Naturality comes from functoriality of the chosen resolution, and compatibility says
-- that precomposing with the localized map of `20.40.0.1` recovers the canonical derived-unit map
-- for abelian global sections.

end AlgebraicGeometry.RingedSpace
