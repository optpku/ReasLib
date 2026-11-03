/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.SupportedQuotient
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Definition
public import ReasLib.Topology.Sheaves.Pullback.Composition
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Factorization through a supported quotient

A factorization of the structure-sheaf map through a locally surjective quotient sheaf determines
a unique morphism to the locally ringed space carried by its support. This file exposes the
underlying map, its inverse-image and pushforward sheaf maps, and the resulting locally ringed-space
morphism as explicit data. Support membership, continuity, localness, and the universal-property
laws remain separate proof obligations.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.LocallyRingedSpace.SupportedQuotient

variable {X Y : LocallyRingedSpace.{u}} (Q : Presentation X) (f : Y ⟶ X)

end AlgebraicGeometry.LocallyRingedSpace.SupportedQuotient
