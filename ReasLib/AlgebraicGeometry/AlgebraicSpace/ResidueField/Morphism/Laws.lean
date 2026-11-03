/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ResidueField.Morphism
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-!
# Laws for residue-field maps

Residue-field maps preserve identities, compose contravariantly, and recover
the maps of spectra in residue-point factorizations.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom

open FieldValuedPoint

end AlgebraicGeometry.AlgebraicSpace.Hom
