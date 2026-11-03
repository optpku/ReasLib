/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Morphisms.Thickening.FiniteOrder
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

/- Lemma 37.3.3 (1): in a cartesian morphism to a finite-order thickening, the closed
and ambient maps are simultaneously closed immersions. -/

/- Lemma 37.3.3 (2): in a cartesian morphism to a finite-order thickening, the closed
and ambient maps are simultaneously locally of finite type. -/

/- Lemma 37.3.3 (3): in a cartesian morphism to a finite-order thickening, the closed
and ambient maps are simultaneously locally quasi-finite. -/
@[stacks 09ZW] #check
  (AlgebraicGeometry.Thickening.Hom.locallyQuasiFinite_iff_of_isPullback :
    ∀ {T U : AlgebraicGeometry.Thickening.{u}} (g : T ⟶ U)
      (sq : IsPullback T.hom g.left g.right U.hom)
      [AlgebraicGeometry.IsFiniteOrderThickening U.hom],
      AlgebraicGeometry.LocallyQuasiFinite g.left ↔
        AlgebraicGeometry.LocallyQuasiFinite g.right)

/- Lemma 37.3.3 (4): in a cartesian morphism to a finite-order thickening, the closed
and ambient maps have relative dimension `d` simultaneously. -/

/- Lemma 37.3.3 (5): in a cartesian morphism to a finite-order thickening, the relative
differential sheaves of the closed and ambient maps vanish simultaneously. -/

/- Lemma 37.3.3 (6): in a cartesian morphism to a finite-order thickening, the closed
and ambient maps are simultaneously unramified. -/

/- Lemma 37.3.3 (7): in a cartesian morphism to a finite-order thickening, the closed
and ambient maps are simultaneously proper. -/

/- Lemma 37.3.3 (8): in a cartesian morphism to a finite-order thickening, the closed
and ambient maps are simultaneously finite. -/

/- Lemma 37.3.3 (9): in a cartesian morphism to a finite-order thickening, the closed
and ambient maps are simultaneously monomorphisms. -/

/- Lemma 37.3.3 (10): in a cartesian morphism to a finite-order thickening, the closed
and ambient maps are simultaneously immersions. -/

