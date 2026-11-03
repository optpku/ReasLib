/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.PullbackComparison

/-!
# The induced morphism of fibre products after a map of formal algebraic spaces

For morphisms `f : X ⟶ Z`, `g : Y ⟶ Z`, and `h : Z ⟶ T` of formal algebraic
spaces over a scheme `S`, the comparison
`pullback.mapDesc f g h : pullback f g ⟶ pullback (f ≫ h) (g ≫ h)` is
representable by schemes, locally of finite type, locally quasi-finite,
separated, and a monomorphism. If `h` is separated then it is a closed
immersion; if `h` is quasi-separated then it is quasi-compact.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

/- Lemma 87.30.3 (1): The canonical fibre-product comparison induced by a morphism of formal algebraic
spaces over a scheme is representable by schemes. -/

/- Lemma 87.30.3 (2): The canonical fibre-product comparison induced by a morphism of formal algebraic
spaces over a scheme is representably locally of finite type. -/

/- Lemma 87.30.3 (3): The canonical fibre-product comparison induced by a morphism of formal algebraic
spaces over a scheme is representably locally quasi-finite. -/

/- Lemma 87.30.3 (4): The canonical fibre-product comparison induced by a morphism of formal algebraic
spaces over a scheme is representably separated. -/

/- Lemma 87.30.3 (5): The canonical fibre-product comparison induced by a morphism of formal algebraic
spaces over a scheme is representably a monomorphism. -/

/- Lemma 87.30.3 (6): The canonical fibre-product comparison induced by a separated morphism of formal
algebraic spaces over a scheme is representably a closed immersion. -/

/- Lemma 87.30.3 (7): The canonical fibre-product comparison induced by a quasi-separated morphism of
formal algebraic spaces over a scheme is representably quasi-compact. -/

end AlgebraicGeometry.FormalAlgebraicSpace
