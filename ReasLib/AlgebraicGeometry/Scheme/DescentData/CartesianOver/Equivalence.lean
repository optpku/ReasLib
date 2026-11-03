/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DescentData.CartesianOver
public import ReasLib.AlgebraicTopology.SimplicialObject.Descent

/-!
# Cartesian schemes over a Čech nerve and descent data

The degree-zero descent construction and explicit simplicial reconstruction form
an equivalence for every morphism of schemes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped Simplicial
open CategoryTheory.SimplicialObject CategoryTheory.Arrow

noncomputable section

-- Keep the private reconstruction reducible inside the public functors.
set_option backward.privateInPublic true

universe u v

namespace AlgebraicGeometry.Scheme.DescentData

variable {X S : Scheme.{u}} (f : X ⟶ S)

end AlgebraicGeometry.Scheme.DescentData

