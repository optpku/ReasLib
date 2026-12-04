/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.AffineComparison.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Differentials
import Mathlib.Tactic.CrossRefAttribute

/-!
# The naive cotangent complex and smooth morphisms

This module re-exports the affine comparison maps from polynomial presentations of
section-ring maps to the canonical sheaf presentation, together with the derived
category of module sheaves on a scheme. It also re-exports the theory of relative
differentials for smooth morphisms, where the sheaf of differentials is finite
locally free and its rank gives the local fibre dimension.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Smooth

end AlgebraicGeometry.Smooth
