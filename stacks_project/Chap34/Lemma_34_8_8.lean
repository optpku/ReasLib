/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Cover.Ph.Stability
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace AlgebraicGeometry

/- Lemma 34.8.8 (1): if `T' ⟶ T` is an isomorphism, then the singleton family
`{T' ⟶ T}` is a ph covering of `T`. -/

/- Lemma 34.8.8 (2): if `{T_i ⟶ T}` is a ph covering and each `{T_{ij} ⟶ T_i}`
is a ph covering, then the composite family `{T_{ij} ⟶ T}` is a ph covering. -/

/- Lemma 34.8.8 (3): if `{T_i ⟶ T}` is a ph covering and `T' ⟶ T` is any morphism,
then the base-change family `{T_i ×_T T' ⟶ T'}` is a ph covering. -/

end AlgebraicGeometry
