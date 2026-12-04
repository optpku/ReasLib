/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.VirtualNormalBundle.ZeroScheme
public import ReasLib.AlgebraicGeometry.BivariantClass.ZeroScheme
public import ReasLib.AlgebraicGeometry.BivariantClass.VirtualNormalBundle.ClosedImmersion

/-!
# Virtual normal bundles and Gysin maps for zero schemes

This module re-exports the canonical rank-one virtual normal bundle on the
zero scheme of a section of an invertible module. Its underlying module is
the restriction of the invertible module to the zero scheme. The other
imports cover closed-immersion deformation and the compatibility of zero
scheme Gysin maps with proper pushforward and flat pullback.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle

end AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle
