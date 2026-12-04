/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.QuasiCompact

/-!
# Quasi-separated morphisms and affine target covers

This module reexports the characterization of quasi-separated morphisms by
quasi-compactness of the diagonal. Over an affine target this is equivalent to
quasi-separatedness of the source, so it can be tested on the inverse images of
an affine open cover of the target.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.QuasiSeparated

end AlgebraicGeometry.QuasiSeparated
