/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.KrullDimension.Chains
public import ReasLib.Topology.KrullDimension.IrreducibleComponents
public import ReasLib.AlgebraicGeometry.Scheme.Dimension.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Dimension.IrreducibleComponents
public import ReasLib.RingTheory.KrullDimension.FiniteType.PrincipalQuotient
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry

universe u v

/- Remark 111.52.4 (1): the dimension of a scheme is the supremum of the lengths of chains
of irreducible closed subsets. The formula also applies to arbitrary topological spaces. -/

/- Remark 111.52.4 (2): the dimension of a finite-type scheme over a field is the maximum
of the dimensions of its affine opens. -/

/- Remark 111.52.4 (3): the dimension of a Noetherian scheme is the maximum of the dimensions
of its irreducible components. The source omits the necessary nonemptiness qualification:
an empty scheme has no irreducible component attaining a maximum. -/

/- Remark 111.52.4 (4): the dimension of an affine scheme coincides with the Krull dimension
of its ring of global sections `Γ(X, ⊤)`. -/

#check (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim :
    ∀ (R : Type u) [CommSemiring R],
      topologicalKrullDim (PrimeSpectrum R) = ringKrullDim R)

/- Remark 111.52.4 (5): for a finite-type algebra domain over a field, a nonzero nonunit `x`
satisfies `ringKrullDim A = ringKrullDim (A ⧸ Ideal.span {x}) + 1`. The source omits the
necessary nonunit qualification: a unit gives the zero quotient of dimension `⊥`, and
`⊥ + 1 = ⊥` in `WithBot ℕ∞`. -/

