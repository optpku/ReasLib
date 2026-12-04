/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.NormalCrossings.NormalizationConfiguration
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.NormalCrossings.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.J2
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Henselization
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Nagata
public import ReasLib.RingTheory.Henselian.Henselization.Regular

/-!
# Normal crossings divisors and strict henselization

This module collects tools for studying normal crossings divisors after passage to strict
henselizations of local rings. It brings together the characterization by configurations of
distinct points in fibre powers of the normalization, the finiteness of normalization under
Nagata hypotheses, and the compatibility of normalization with strict henselization. The
local algebra imports relate regularity of a Noetherian local ring to regularity of its
strict henselization.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry
