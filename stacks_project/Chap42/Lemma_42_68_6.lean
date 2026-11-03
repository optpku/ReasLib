/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Module.FiniteLength.Determinant.Exact
public import ReasLib.Algebra.Module.FiniteLength.Determinant.Functoriality
public import ReasLib.Algebra.Module.FiniteLength.Determinant.Exact.Naturality
public import ReasLib.Algebra.Module.FiniteLength.Determinant.Exact.ThreeByThree
public import ReasLib.Algebra.Module.FiniteLength.Determinant.Exact.ExteriorPower

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v

namespace Module.FiniteLengthDeterminant

variable {R : Type u} [CommRing R] [IsLocalRing R]

/- Lemma 42.68.6 (1): a short exact sequence of finite-length modules over a local ring has
a canonical determinant-line equivalence, given on nonzero symbols by concatenation. -/

/- Lemma 42.68.6 (2): the canonical determinant-line equivalence is natural under
isomorphisms of short exact sequences. -/

/- Lemma 42.68.6 (3): the row-first and signed column-first determinant maps of an exact
three-by-three diagram agree. -/

/- Lemma 42.68.6 (4): for residue-field vector spaces, the canonical determinant-line map
agrees with concatenation in the top exterior power. -/

end Module.FiniteLengthDeterminant
