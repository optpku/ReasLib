/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Flat.Valuation
import StacksCheckRecall

/-!
# Lifting valuation rings through flat morphisms of algebraic spaces

A flat morphism of algebraic spaces lifts a valuation-ring point of the target after an
extension of valuation rings, provided the closed point of the source spectrum lands in the
image of the map on points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 67.42.4: Let `S` be a scheme. Let `f : X ⟶ Y` be a flat morphism of algebraic
spaces over `S`. Let `Spec(A) ⟶ Y` be a morphism where `A` is a valuation ring. If the
closed point of `Spec(A)` maps to a point of `|Y|` in the image of `|X| ⟶ |Y|`, then there
exists a commutative square `Spec(A') ⟶ X` over `Spec(A) ⟶ Y` where `A → A'` is an
extension of valuation rings in the sense of `IsExtensionOfValuationRings`. -/

end AlgebraicGeometry.AlgebraicSpace
