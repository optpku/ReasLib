/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Kummer.Isomorphisms
public import ReasLib.CategoryTheory.Monoidal.Invertible.Duality

/-!
# Kummer pairs

This module collects the imports for working with an invertible scheme module equipped with a
trivialization of its `n`th tensor power. These include tensor powers and roots of unity,
along with the exact pairings that identify tensor inverses with duals.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry RingedSpace
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.Kummer

end AlgebraicGeometry.Scheme.Modules.Kummer
