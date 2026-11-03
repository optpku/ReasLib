/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePresentation.Over.StalkGluing.FiniteFamily

universe u

/- Lemma 70.18.4. For finitely many pairwise distinct closed points with
quasi-compact open complement, canonical base change gives the equivalence of
finite-presentation algebraic-space categories. For each point, the pulled-back
open `(S.fromSpecStalk (s i)) ⁻¹ᵁ U` is the punctured local spectrum, by
`AlgebraicGeometry.Scheme.preimage_fromSpecStalk_eq_puncturedOpen_of_compl_range`. -/

