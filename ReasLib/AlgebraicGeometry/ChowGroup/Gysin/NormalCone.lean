/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.NormalCone.Nested
public import ReasLib.AlgebraicGeometry.ChowGroup.Fundamental
public import ReasLib.AlgebraicGeometry.ChowGroup.Pushforward
public import ReasLib.AlgebraicGeometry.BivariantClass.ZeroScheme

/-!
# Normal-cone imports for Gysin maps

This module collects the normal-cone comparisons for nested closed immersions
with an effective Cartier outer immersion. It re-exports the imports for
fundamental classes, proper Chow pushforward, and bivariant classes associated
with zero schemes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup.NormalCone

open AlgebraicGeometry.Scheme

end AlgebraicGeometry.ChowGroup.NormalCone
