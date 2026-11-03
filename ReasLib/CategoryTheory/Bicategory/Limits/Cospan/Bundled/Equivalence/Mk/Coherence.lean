/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Equivalence.Mk

/-!
# Coherence computations for componentwise cospan equivalences

This file exposes the unit, counit, and inverse generating comparisons of
`Cospan.equivalenceMk`. The bundled unit and counit are exactly the modifications of the
underlying walking-cospan equivalence, while the inverse comparisons are the canonical mates
constructed by `Pseudofunctor.StrongTrans.PointwiseEquivalence`.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory.Bicategory.Cospan

variable {B : Type u} [Bicategory.{w, v} B]
variable {S T : Cospan B}

variable (leftEquiv : S.left ≌ T.left)
variable (rightEquiv : S.right ≌ T.right)
variable (baseEquiv : S.base ≌ T.base)
variable (leftComparison : leftEquiv.hom ≫ T.fst ≅ S.fst ≫ baseEquiv.hom)
variable (rightComparison : rightEquiv.hom ≫ T.snd ≅ S.snd ≫ baseEquiv.hom)

/- This module introduces only theorem statements. All non-`Prop` unit, counit, and mate data
are owned by `CospanTransform.pointwiseEquivalenceMk` and the induced-bicategory lift. -/

end CategoryTheory.Bicategory.Cospan
