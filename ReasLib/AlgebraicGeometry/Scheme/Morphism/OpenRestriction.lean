/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-!
# Quasi-separated morphisms of schemes

This module re-exports the theory of scheme morphisms with quasi-compact diagonal. It includes
the characterization of quasi-separated schemes by quasi-compact intersections of affine
opens, and the locality on the target and stability under composition and base change of
quasi-separated morphisms. It also provides the localization description of sections on a
basic open of a quasi-compact, quasi-separated open subscheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

namespace Hom

end Hom

end AlgebraicGeometry.Scheme
