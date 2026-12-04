/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Cohomology.AlphaP
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Smooth
public import ReasLib.AlgebraicGeometry.Crystalline.Frobenius.Relative

/-!
# Relative Frobenius, smooth morphisms and crystalline cohomology

This module brings together the relative crystalline Frobenius setup, the
scheme-theoretic imports for Frobenius of smooth morphisms and the crystalline
cohomology imports for iterated `α_p`-covers. These covers are locally described
by successive adjunctions of `p`-th roots.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Hom
open SheafOfModules

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Crystalline

end AlgebraicGeometry.Scheme.Crystalline
