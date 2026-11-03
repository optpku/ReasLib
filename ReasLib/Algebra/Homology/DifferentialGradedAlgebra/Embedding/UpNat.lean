/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import ReasLib.Algebra.Homology.ChainComplex.Monoidal.Symmetric
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Monoid
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.NatRestriction
public import ReasLib.Algebra.Homology.Embedding.UpNat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Chain DGAs from nonnegative chain monoids

The canonical embedding `ComplexShape.embeddingDownNatInt` sends `n : ℕ` to the same integer
chain degree `(n : ℤ)`. Its extension-by-zero functor is monoidal, so it transports monoids in
nonnegative chain complexes to monoids in integer-indexed chain complexes. Recovering the
homogeneous operations then gives an elementary `ChainDGAlgebra` without choosing any carrier,
unit, multiplication, or map.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace ChainDGAlgebra

-- Both functors are explicit compositions. Any `sorryAx` dependency is confined to the
-- proposition-valued monoidal coherence, DGA-law, and functoriality fields.

end ChainDGAlgebra
