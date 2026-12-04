/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.InjectiveHull

/-!
# Cohomology imports for punctured spectra

This module re-exports the punctured spectrum of a local ring, obtained
by removing the closed point from its prime spectrum, together with
injective hulls of modules and the global-functions action on scheme
cohomology. It also makes affine, étale, and quasi-compact morphisms
available in this setting.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
