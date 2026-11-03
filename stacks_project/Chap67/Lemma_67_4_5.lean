/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PullbackComparison

/-!
# The induced morphism of fibre products after a map of algebraic spaces

For morphisms `f : X ⟶ Z`, `g : Y ⟶ Z`, and `h : Z ⟶ T` of algebraic spaces over a
scheme `S`, the comparison `pullback.mapDesc f g h : pullback f g ⟶ pullback (f ≫ h) (g ≫ h)`
is representable, locally of finite type, locally quasi-finite, separated, and a
monomorphism in the sense of Definition 65.5.1. If `h` is locally separated then it is
an immersion; if `h` is separated then it is a closed immersion; if `h` is
quasi-separated then it is quasi-compact.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 67.4.5 (1): let `S` be a scheme and let `f : X ⟶ Z`, `g : Y ⟶ Z`, and
`h : Z ⟶ T` be morphisms of algebraic spaces over `S`. The induced morphism
`pullback.mapDesc f g h : pullback f g ⟶ pullback (f ≫ h) (g ≫ h)` is
representable. -/

/- Lemma 67.4.5 (2): let `S` be a scheme and let `f : X ⟶ Z`, `g : Y ⟶ Z`, and
`h : Z ⟶ T` be morphisms of algebraic spaces over `S`. The induced morphism
`pullback.mapDesc f g h` is locally of finite type in the sense of
Definition 65.5.1. -/

/- Lemma 67.4.5 (3): let `S` be a scheme and let `f : X ⟶ Z`, `g : Y ⟶ Z`, and
`h : Z ⟶ T` be morphisms of algebraic spaces over `S`. The induced morphism
`pullback.mapDesc f g h` is locally quasi-finite in the sense of
Definition 65.5.1. -/

/- Lemma 67.4.5 (4): let `S` be a scheme and let `f : X ⟶ Z`, `g : Y ⟶ Z`, and
`h : Z ⟶ T` be morphisms of algebraic spaces over `S`. The induced morphism
`pullback.mapDesc f g h` is separated in the sense of Definition 65.5.1. -/

/- Lemma 67.4.5 (5): let `S` be a scheme and let `f : X ⟶ Z`, `g : Y ⟶ Z`, and
`h : Z ⟶ T` be morphisms of algebraic spaces over `S`. The induced morphism
`pullback.mapDesc f g h` is a monomorphism in the sense of Definition 65.5.1. -/

/- Lemma 67.4.5 (6): let `S` be a scheme and let `f : X ⟶ Z`, `g : Y ⟶ Z`, and
`h : Z ⟶ T` be morphisms of algebraic spaces over `S`. If `h` is locally
separated, then `pullback.mapDesc f g h` is an immersion. -/

/- Lemma 67.4.5 (7): let `S` be a scheme and let `f : X ⟶ Z`, `g : Y ⟶ Z`, and
`h : Z ⟶ T` be morphisms of algebraic spaces over `S`. If `h` is separated, then
`pullback.mapDesc f g h` is a closed immersion. -/

/- Lemma 67.4.5 (8): let `S` be a scheme and let `f : X ⟶ Z`, `g : Y ⟶ Z`, and
`h : Z ⟶ T` be morphisms of algebraic spaces over `S`. If `h` is quasi-separated,
then `pullback.mapDesc f g h` is quasi-compact in the sense of Definition 65.5.1. -/

end AlgebraicGeometry.AlgebraicSpace
