/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.GeometricOrbit
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PreRelation

/- Lemma 83.5.5 (1): if `P` is a pre-equivalence relation over `B` and `bbar` is a geometric
point of `B`, then the weak orbit of `u` is the set of `u'` for which there exists
`r : Over.mk bbar.hom ⟶ P.left` with `r ≫ P.s = u` and `r ≫ P.t = u'`. -/

/- Lemma 83.5.5 (2): if `P` is a pre-equivalence relation over `B` and `bbar` is a geometric
point of `B`, then the orbit of `u` is the set of `u'` for which there exist a field-valued
point `q` of `B` factoring through `bbar` and `r : Over.mk q.hom ⟶ P.left` with `r ≫ P.s`
and `r ≫ P.t` equal to the images of `u` and `u'` along `φ.sliceHom`. -/

end AlgebraicGeometry.AlgebraicSpace.PreRelation
