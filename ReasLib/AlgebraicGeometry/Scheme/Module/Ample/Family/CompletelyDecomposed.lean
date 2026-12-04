/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Family.Blowup
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CompletelyDecomposed

/-!
# Completely decomposed morphisms and ample families

This module re-exports proper morphisms and the setup for studying ample
families on blowups. It also exports completely decomposed families of
scheme morphisms, for which each residue-field point of the target lifts
through some member of the family over the same residue field.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules.AmpleFamily

end AlgebraicGeometry.Scheme.Modules.AmpleFamily
