/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.VirtualNormalBundle.ClosedImmersion
public import ReasLib.AlgebraicGeometry.ChowGroup.Relative.Cycle
public import ReasLib.RingTheory.CohenMacaulay.Ring

/-!
# Imports for virtual normal bundles over Cohen–Macaulay bases

This module re-exports the modules on virtual normal bundles of closed
immersions and cycles graded by a relative dimension function. It also
re-exports the Cohen–Macaulay condition for Noetherian rings, expressed
using their localizations at prime ideals.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle

end AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle
