/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Normalization.Birational
import StacksCheckRecall

/-!
# Factorization of integral birational morphisms through normalization

An integral birational morphism of decent algebraic spaces with finitely many
irreducible components receives the absolute normalization of its target, and
the resulting factor is identified with the absolute normalization of its
source.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Normalization

/- Lemma 68.22.9: Let `S` be a scheme. Let `f : X ⟶ Y` be an integral
birational morphism of decent algebraic spaces over `S` which have finitely
many irreducible components. Then there is a factorization
`β : Y.normalization ⟶ X` of `Y.normalizationTo` through `f`, and an
isomorphism `e : Y.normalization ≅ X.normalization` identifying `β` with
`X.normalizationTo`. -/

/- A morphism `β : Y.normalization ⟶ X` factoring `Y.normalizationTo` through
an integral birational morphism `f : X ⟶ Y` of decent algebraic spaces with
finitely many irreducible components is identified with `X.normalizationTo` by
an isomorphism `Y.normalization ≅ X.normalization`. -/

end AlgebraicGeometry.AlgebraicSpace.Normalization
