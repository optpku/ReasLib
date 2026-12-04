/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.Ordered.Functoriality
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.PrincipalOpen

/-!
# Maps for principal-open Čech constructions

This module brings together the principal-open Čech construction and the
maps on ordered Čech terms. The ordered maps act on the summands for
individual intersections and assemble diagonally on the finite biproducts.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace ModuleCech

variable {X : Scheme.{u}}

end ModuleCech

end
