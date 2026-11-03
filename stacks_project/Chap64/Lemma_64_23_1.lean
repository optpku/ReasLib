/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf.ProjectiveCurve

/-!
# Point counts on a smooth projective curve over a finite field

Rationality of `L(X, ℚ_[ℓ])`, the integer characteristic polynomial of
`π_X^*` on `H_c^1`, the resulting point-count formula, and the bound
`‖α‖ < q` on complex roots.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Etale AlgebraicGeometry.SchemeOverField
open AlgebraicGeometry.Curve
open scoped AlgebraicGeometry MonoidalCategory Polynomial

namespace AlgebraicGeometry.Scheme.Etale
namespace ZEllSheaf

variable {k : Type u} [Field k] [Fintype k]
variable {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
variable {ℓ : ℕ} [Fact ℓ.Prime]
variable {X : SchemeOverField k} [IsNoetherian X.left]
variable [Curve X] [Smooth X.hom]  [GeometricallyIrreducible X.hom]
variable [HasSheafify X.left.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ (Y : Scheme.{u}) (V : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}]
variable (P : Compactification.Of (Spec (CommRingCat.of k)) X)
variable [Etale (Compactification.Of.ι P)]
variable [∀ G : X.left.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
    (etaleRestriction (Compactification.Of.ι P)).op.HasLeftKanExtension G]
variable [HasWeakSheafify (Scheme.smallEtaleTopology (Over.left P.obj.right)) AddCommGrpCat.{u}]
variable [HasSheafify (Scheme.smallEtaleTopology (Over.left P.obj.right)) AddCommGrpCat.{u}]
variable [HasExt.{u} (Sheaf (Scheme.smallEtaleTopology (Over.left P.obj.right)) AddCommGrpCat.{u})]
variable [∀ Z : Scheme.{u},
    HasInjectiveResolutions (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})]

/- Compactly supported geometric cohomology in degree one of the constant
`ℚ_[ℓ]`-sheaf on a smooth projective geometrically irreducible curve has
dimension `2 * genus X`. -/

/- Lemma 64.23.1 (1). The L-function `L(X, ℚ_[ℓ])` of the constant sheaf on a
smooth projective geometrically irreducible curve over a finite field is a
rational function, regular at `0`. -/

/- Explicit Euler expression of `L(X, ℚ_[ℓ])` in the projective curve case:
`det(1 - π_X^* T | H_c^1) / ((1 - T)(1 - q T))`. -/

/- Lemma 64.23.1 (2). The `2g` eigenvalues of `π_X^*` on
`H_c^1(X_k̄, ℚ_[ℓ])` are algebraic integers independent of `ℓ`, encoded as one
monic integer characteristic polynomial of degree `2 * genus X`. -/

/- Lemma 64.23.1 (3). If `Q` lifts the characteristic polynomial of `π_X^*` on
`H_c^1` and `[K : k] = n`, then
`#X(K) = 1 - ∑ α^n + q^n` as a complex identity on the roots of `Q`. -/

/- Point-count identity in `ℚ_[ℓ]` as the Lefschetz trace of `π_X^{*n}` on
`H_c^1` of the constant sheaf. -/

/- Lemma 64.23.1 (4). Every complex root `α` of the integer characteristic
polynomial of `π_X^*` on `H_c^1` satisfies `‖α‖ < q`. -/

end ZEllSheaf
end AlgebraicGeometry.Scheme.Etale
