/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.VirtualNormalBundle.IdealSurjection
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Dual
public import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroScheme
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorUnit

/-!
# Virtual normal bundles of zero schemes

A section of an invertible module determines a canonical rank-one virtual normal bundle
on its zero scheme, with underlying module the pullback of the invertible module.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalClosed

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle

end AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle
