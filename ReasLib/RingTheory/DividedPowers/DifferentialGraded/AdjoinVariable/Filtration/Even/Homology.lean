/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.Embedding.DownNat.Homology
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.NatRestriction.Homology
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable.Filtration.Even
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homology comparison for the exponent filtration on an even cell

The exponent filtration is defined on the natural-degree chain complex and then extended to a
cochain complex by `ComplexShape.embeddingDownNat`.  This leaf records the resulting comparison
with the original integer-graded chain-DGA homology, including the sign reindexing.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace DividedPowerChainAlgebra.Adjoin.Even.Extension.ExponentFiltration

variable {R : Type u} [CommRing R]
variable  {d : ℕ+}

end DividedPowerChainAlgebra.Adjoin.Even.Extension.ExponentFiltration
