/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Gorenstein
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CohenMacaulay
public import ReasLib.AlgebraicGeometry.Scheme.Gorenstein.CohenMacaulay

/-!
# Gorenstein and Cohen--Macaulay morphisms

This module re-exports the Gorenstein and Cohen--Macaulay conditions for
scheme morphisms. The pointwise definitions combine flatness at a source
point with Gorensteinness or Cohen--Macaulayness of the local ring of its
fibre. The imports also provide the corresponding scheme and local ring
properties.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Gorenstein

end AlgebraicGeometry.Gorenstein
