/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.MapAnnihilation
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.OpenComplement
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Proper
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Pullback

/-!
# Comparison with completed coherent pushforward

A formal pullback isomorphism along a proper morphism that is an isomorphism away from a
closed set gives a map to the completed pushforward with uniformly annihilated kernel and
cokernel.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

variable {X Y : Scheme.{u}}

end AlgebraicGeometry.Scheme.CoherentFormalModules
