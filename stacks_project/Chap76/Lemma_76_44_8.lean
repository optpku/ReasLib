/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.RegularImmersion.Composition
import StacksCheckRecall

/-!
# Composition of regular immersions of algebraic spaces

Koszul-regular and `H₁`-regular immersions of algebraic spaces are stable under
composition. An `H₁`-regular immersion followed by a quasi-regular immersion is
quasi-regular.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 76.44.8 (1): If `i : Z ⟶ Y` and `j : Y ⟶ X` are Koszul-regular
immersions of algebraic spaces over a scheme `S`, then so is `i ≫ j`. -/

/- Lemma 76.44.8 (2): If `i : Z ⟶ Y` and `j : Y ⟶ X` are `H₁`-regular
immersions of algebraic spaces over a scheme `S`, then so is `i ≫ j`. -/

/- Lemma 76.44.8 (3): If `i : Z ⟶ Y` is an `H₁`-regular immersion of
algebraic spaces over a scheme `S` and `j : Y ⟶ X` is a quasi-regular
immersion, then `i ≫ j` is a quasi-regular immersion. -/

end AlgebraicGeometry.AlgebraicSpace
