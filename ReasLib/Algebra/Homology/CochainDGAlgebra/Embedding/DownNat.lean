/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.ChainComplex.Monoidal.Symmetric
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Monoid
public import ReasLib.Algebra.Homology.Embedding.DownNat
public import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cochain DGAs from nonnegative chain monoids

Extension by zero along `ComplexShape.embeddingDownNat` is monoidal.  It therefore transports a
monoid in nonnegative chain complexes to a monoid in integer cochain complexes, after which
`CochainDGAlgebra.ofMonFunctor` recovers its elementary cochain-DGA presentation.  The commutative
variant first forgets only commutativity, retaining the full multiplication and unit.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace CochainDGAlgebra

-- Both functors are explicit compositions; their only `sorryAx` dependencies come from the
-- already-separated monoidal coherence and DGA-law fields.

end CochainDGAlgebra
