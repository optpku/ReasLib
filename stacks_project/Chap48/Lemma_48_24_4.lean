/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Gorenstein
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open RingedSpace.ModuleDerived
open RingedSpace.ModuleDerived.KFlat
open DerivedCategory.DerivedTensor.Right.Monoidal

universe u

/- Lemma 48.24.4 (1): A locally Noetherian scheme carrying a dualizing complex is
Gorenstein exactly when that complex is tensor-invertible in `D(𝒪_X)`. -/

/- Lemma 48.24.4 (2): The local ring at `x` is Gorenstein exactly when the derived
stalk of a dualizing complex at `x` is tensor-invertible. -/

/- Lemma 48.24.4 (3): The locus where the local rings of a locally Noetherian scheme
with a dualizing complex are Gorenstein is open. -/

/- Lemma 48.24.4 (4): The open subscheme on the Gorenstein locus is Gorenstein. -/

/- Lemma 48.24.4 (5): On a Gorenstein scheme, a dualizing complex exists exactly when
the structure sheaf in degree zero is dualizing. -/

#check (AlgebraicGeometry.Scheme.gorensteinLocus : ∀ (X : Scheme.{u}), Set X)

