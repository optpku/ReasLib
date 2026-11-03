/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Free.Resolution
import StacksCheckRecall

@[expose] public section

universe u v

variable {R : Type u} [CommRing R]
variable (B : CochainDGAlgebra.{u, v} R)

/-!
# Lemma 22.38.1 (0BZ7)

The source replacement is owned by
`CochainDGAlgebra.Free.KFlatResolution`: it packages the resolving DGA, its
free graded-algebra presentation, K-flatness, and the quasi-isomorphism to the
target. No partial generator-adjoining constructor is exposed.
-/

/- The unrestricted source-facing statement uses the actual carrier lift.  The resolving
carrier and its word basis therefore live in `max u v`, while the coefficient ring and the
original DGA remain the given `R` and `B`. -/

/- This is the concrete comparison retained by the facade.  Its degreewise components are the
canonical `ULift.up` equivalences, so cohomology comparisons can use the faithful carrier lift. -/

/- For a selected lifted resolution `P`, the source-facing comparison to the original `B` is
the heterogeneous map obtained by lowering only the target component. -/

