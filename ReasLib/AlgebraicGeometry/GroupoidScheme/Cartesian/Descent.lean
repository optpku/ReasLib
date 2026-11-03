/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Cartesian.ActionEquivalence
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.DescentData

/-!
# Descent for cartesian groupoid schemes

This module constructs the equivalence between groupoid schemes cartesian over a Čech
groupoid and descent data for the corresponding morphism of schemes.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.GroupoidScheme.CartesianOver

open Scheme.DescentData
open GroupoidScheme.Action.System

/-! This section identifies actions of the Čech groupoid with chosen descent data. -/

end AlgebraicGeometry.GroupoidScheme.CartesianOver
