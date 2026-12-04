/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.AffineDescent

/-!
# Quasi-compact morphisms and descent tools

This module reexports the criterion that if a composite is quasi-compact and its
first map is surjective, then its second map is quasi-compact. The proof uses the
fact that continuous images of quasi-compact sets are quasi-compact. The module
also reexports the affine descent and cover refinement API.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.QuasiCompact

end AlgebraicGeometry.QuasiCompact
