/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Alteration.RegularSource
import StacksCheckRecall

/-!
# Regular alterations imply finite normalization

A Noetherian integral algebraic space admitting an alteration from a regular
algebraic space has finite absolute normalization and a dense regular open
subspace.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsAlteration

/- Lemma 89.7.1 (1) Let `S` be a scheme. Let `Y` be a Noetherian integral
algebraic space over `S`. If `f : X ⟶ Y` is an alteration with `X` regular,
then the normalization `Y.normalizationTo : Y.normalization ⟶ Y` is finite. -/

/- Lemma 89.7.1 (2) Let `S` be a scheme. Let `Y` be a Noetherian integral
algebraic space over `S`. If `f : X ⟶ Y` is an alteration with `X` regular,
then `Y` has a dense open subspace which is regular. -/

end IsAlteration

end AlgebraicGeometry.AlgebraicSpace
