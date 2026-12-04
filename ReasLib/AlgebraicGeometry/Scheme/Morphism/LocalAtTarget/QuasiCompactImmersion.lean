/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.Separated
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.OpenImmersion

/-!
# Immersions and quasi-compactness

This module reexports the API for immersions, including their factorization as a
closed immersion followed by an open immersion and their Zariski locality on the
target. It also collects the accompanying imports for quasi-compactness,
separatedness, and descent of open immersions.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.QuasiCompactImmersion

end AlgebraicGeometry.QuasiCompactImmersion
