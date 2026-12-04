/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.VirtualNormalBundle.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.Normal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Normal.Duality
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Dual

/-!
# Normal sheaves and virtual normal bundles

This module re-exports the closed-immersion virtual normal bundle imports
alongside normal and conormal sheaf duality. The normal sheaf is the dual
of the conormal sheaf. For finite locally free modules, the dual is again
finite locally free and the canonical biduality map is an isomorphism.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle

end AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle
