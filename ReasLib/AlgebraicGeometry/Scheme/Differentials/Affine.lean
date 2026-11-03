/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Differentials.OpenSubset
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derivation.Affine

/-!
# Relative differentials on affine opens

For a morphism of schemes, sections of the relative differential sheaf on a compatible affine
open are canonically characterized by the Kähler differentials of the induced map on section
rings.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped AlgebraicGeometry RelativeDerivation

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeDifferentials

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.RelativeDifferentials
