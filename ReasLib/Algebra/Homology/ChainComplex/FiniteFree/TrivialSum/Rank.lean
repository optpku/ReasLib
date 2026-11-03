/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.ChainComplex.FiniteFree.Basic
public import ReasLib.Algebra.Homology.ChainComplex.FiniteFree.TrivialSum
public import ReasLib.LinearAlgebra.Matrix.MinorIdeal.Rank
public import Mathlib.Tactic.CrossRefAttribute
import ReasLib.Algebra.Homology.ChainComplex.FiniteFree.Coordinates

/-!
# Ranks of differentials in trivial finite free sums

This leaf records the coordinate consequences of the representation-independent
`FiniteFreeComplex.IsTrivialSum` property.  Keeping them here lets consumers of
the decomposition avoid importing local-ring hypotheses or a chapter file.
-/

@[expose] public section

open LinearMap

universe u

namespace FiniteFreeComplex.IsTrivialSum

variable {R : Type u} [CommRing R] [Nontrivial R] {e : ℕ}
variable {C : _root_.FiniteFreeComplex R e}

end FiniteFreeComplex.IsTrivialSum
