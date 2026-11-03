/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Adjunction.SimplicialResolution.Realization
import StacksCheckRecall

@[expose] public section

/-!
@stack 08ND

# Contracting an adjunction resolution

This is the source-facing facade for Lemma 14.34.3.  Its primary statements use the canonical
resolution determined by the adjunction; arbitrary realizations remain available through
transport bridges in `ReasLib`.
-/

open CategoryTheory

universe uA uS vA vS

namespace CategoryTheory.Adjunction.SimplicialResolution

variable {A : Type uA} {S : Type uS} [Category.{vA} A] [Category.{vS} S]
variable {U : S ⥤ A} {V : A ⥤ S} (adj : U ⊣ V)

/- Lemma 14.34.3 (1): after postcomposition by the right adjoint, the canonical resolution
augmentation is a simplicial homotopy equivalence. -/

/- Lemma 14.34.3 (2): after precomposition by the left adjoint, the canonical resolution
augmentation is a simplicial homotopy equivalence. -/

/- The postcomposed resolution carries the order-reversed, last extra degeneracy, whose generic
owner supplies both a concrete contraction and the resulting homotopy equivalence. -/

/- The precomposed resolution carries Mathlib's standard initial extra degeneracy and hence its
canonical concrete contraction. -/

/- Compatibility projections retain the previously exposed inverses and homotopy
equivalences. -/

/- The same construction is available for every realization of the comonad formulas, with the
inverse and both homotopies retained as a bundled equivalence rather than only as a property. -/
variable {X : SimplicialObject (A ⥤ A)} (hX : adj.toComonad.Realizes X)

end CategoryTheory.Adjunction.SimplicialResolution
