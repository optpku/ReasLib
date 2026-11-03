/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Module

/-!
# Support bounds for enriched Hom complexes

The support of `Hom^•(K, L)` reverses the support direction of `K` and preserves that of `L`.
This file records both exact cutoff formulas and the corresponding bounded-above, bounded-below,
and bounded object-property API for complexes in any linear preadditive category.
-/

@[expose] public section

universe w v u

open CategoryTheory

namespace CochainComplex.HomComplex

variable {R : Type w} [CommRing R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
variable {K L : CochainComplex C ℤ}

/- Proof strategy: apply `degreeIso` and the finite-support window; outside `b - a`, either
the source factor is zero below `a` or the target factor is zero above `b`. -/

/- Proof strategy: use the same degree-support decomposition with the reversed cutoff
`a - b`, invoking `degreeFamily_isZero_of_source` and `degreeFamily_isZero_of_target`
from `CochainComplex.HomComplex.FiniteWindow`. -/

/- Proof strategy: unpack the two support witnesses and apply `isStrictlyLE` to obtain a
uniform upper cutoff for the Hom complex. -/

/- Proof strategy: unpack the support witnesses and apply `isStrictlyGE` to obtain a
uniform lower cutoff for the Hom complex. -/

/- Proof strategy: split `hK` and `hL` with `CochainComplex.bounded_iff`, then combine the upper
and lower support bounds and repackage them with the same characterization. -/

end CochainComplex.HomComplex
