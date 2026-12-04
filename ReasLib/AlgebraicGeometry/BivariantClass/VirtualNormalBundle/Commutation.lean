/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.VirtualNormalBundle.ClosedImmersion
public import ReasLib.AlgebraicGeometry.BivariantClass.Commutation

/-!
# Bivariant commutation imports for virtual normal bundles

This module re-exports the general bivariant commutation interface alongside
the deformation imports for closed immersions with virtual normal bundles.
The latter cover base change of virtual normal bundles and comparison of the
normal cone with the normal bundle.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle

end AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle
