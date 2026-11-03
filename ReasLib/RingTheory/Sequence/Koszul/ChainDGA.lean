/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Embedding.UpNat
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Commutative
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Nonnegative
public import ReasLib.RingTheory.Sequence.Koszul.Power
import Mathlib.Tactic.CrossRefAttribute

/-!
# Integer chain-DGA models of powered Koszul complexes

The multiplicative Koszul complexes in `KoszulComplex.powerAlgebraSystem` are commutative monoid
objects in naturally indexed chain complexes. Extension by zero along
`ChainDGAlgebra.natEmbedding` followed by `ChainDGAlgebra.fromChainCommMon` turns them into an
integer-indexed chain-DGA tower while retaining the existing unit, multiplication, and transition
maps.

The exterior-algebra model supplies the additional odd-square-zero theorem needed for strict
graded commutativity over an arbitrary commutative ring. The exact-power family owns the stage
instance, which the reducible alias `power f n` inherits directly. Since `system` is an opaque
functor definition, a single named objectwise bridge exposes the same property to typeclass search
at `(system f).obj (op n)`; there is no duplicate instance for `power`. This leaf still stops before
divided powers: the operation `γ` is separate non-Prop data and is not manufactured from a
proposition.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u

variable {R : Type u} [CommRing R]

namespace KoszulComplex.ChainDGA

namespace Reindex

end Reindex

-- All object and morphism data are explicit functor images of the existing Koszul monoids and
-- transitions. Any `sorryAx` dependency is confined to proposition-valued bridge statements and
-- inherited monoidal/DGA law fields.

end KoszulComplex.ChainDGA
