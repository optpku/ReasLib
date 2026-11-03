/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.PresentationDeterminant
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry SheafOfModules
open scoped AlgebraicGeometry

universe u

/- Lemma 48.29.1: for a short exact presentation by finite locally free `𝒪_X`-modules,
the canonical determinant map, expressed in the internal-Hom target, is an isomorphism on the
stalk at `x` exactly when its virtual rank is nonnegative and the presented module is finite
locally free of that rank near `x`. -/

/- Lemma 48.29.1 (tensor target): the internal-Hom map corresponds to a unique map into the
determinant-dual tensor target of the source. -/

