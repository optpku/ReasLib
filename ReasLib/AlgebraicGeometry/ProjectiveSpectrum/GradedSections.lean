/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology

/-!
# Truncated graded sections on projective spectra

This leaf owns the direct-sum carrier formed from degree-zero cohomology of an
arbitrary integer-indexed family of modules on `Proj`.  It deliberately does
not assume that the family is supplied by tensor powers of an invertible
module, so it applies equally to externally specified twist families.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u v

namespace AlgebraicGeometry.Proj

end AlgebraicGeometry.Proj
