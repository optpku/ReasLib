/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dominant
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ResidueField.Degree
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Degree
import StacksCheckRecall

/-!
# Composition of degrees of morphisms of integral algebraic spaces

The degree of a composite dominant locally finite type morphism of integral
algebraic spaces is the product of the degrees, matching the tower law for
finite residue-field extensions.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace

namespace Hom

/- Lemma 72.5.3: Let `S` be a scheme. Let `X`, `Y`, `Z` be integral algebraic
spaces over `S`. Let `f : X ⟶ Y` and `g : Y ⟶ Z` be dominant morphisms
locally of finite type. Assume any of the equivalent conditions (1)–(5) of
Lemma 72.5.1, equivalently `FiniteResidueFieldExtension`, hold for `f` and
`g`. Then `degree (f ≫ g) = degree f * degree g`. In source notation this is
`deg(X/Z) = deg(X/Y) * deg(Y/Z)`. -/

end Hom

end AlgebraicGeometry.AlgebraicSpace
