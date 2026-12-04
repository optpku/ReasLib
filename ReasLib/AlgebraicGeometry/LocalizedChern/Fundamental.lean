/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocalizedChern.RegularImmersion
public import ReasLib.AlgebraicGeometry.ChowGroup.Relative.Cycle

/-!
# Fundamental cycle imports for localized Chern classes

This module re-exports the localized Chern setup for regular immersions
alongside the cycle interfaces for relative Chow groups. These include
fundamental cycles in a fixed dimension and associated cycles of closed
subschemes with coefficients given by lengths at generic points.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

open AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle

end AlgebraicGeometry.LocalizedChern
