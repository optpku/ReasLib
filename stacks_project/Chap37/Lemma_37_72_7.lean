/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.UniversalContractionNeighborhood
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

/- Lemma 37.72.7: the special-fibre hypotheses for a proper commutative triangle
give one open neighbourhood of `Yₛ` on which target and source flatness, the
fibre-dimension bound, degree-one vanishing, and the structure-sheaf isomorphism
hold and remain true after every base change `S' ⟶ S`. -/

