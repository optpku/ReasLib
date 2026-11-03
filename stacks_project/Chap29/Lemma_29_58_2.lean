/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField.Factorization
import StacksCheckRecall

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

/- Lemma 29.58.2: if `f : Y ⟶ X` maps a reduced scheme into a subset `E` of a locally
Noetherian scheme and the points of `E` have no nontrivial specializations among themselves,
then `f` factors through the canonical map from the coproduct of their residue-field spectra. -/

