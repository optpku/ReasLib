/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap50.Remark_50_14_2_ChernAction
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.ProjectiveBundle.DerivedDecomposition
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open RingedSite.Hom
open AlgebraicGeometry.Scheme.DeRham.DerivedPushforward
open scoped MonoidalCategory TensorProduct

noncomputable section

-- Local instance justification (defeq pin): the shifted pullback/action formula uses the same canonical total-derived direct-image shift as its components.

universe u

namespace AlgebraicGeometry.Scheme.DeRham
namespace ProjectiveBundle

variable {S X P : Scheme.{u}} {E : X.Modules}
variable (f : X ⟶ S) (E : X.Modules) (r : ℕ)
variable [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
variable (π : P ⟶ X) 

/- Remark 50.14.2 (1): the derived projective-bundle map defined by the powers of
`c₁ᵈᴿ(𝒪_P(1))` is an isomorphism. -/

/- Remark 50.14.2 (2): the zeroth component of the projective-bundle map is the
canonical derived pullback `c_{P/X}`. -/

/- Remark 50.14.2 (3): after normalizing its recursive degree, the `t`-fold
tautological first-Chern action is the class action of `c₁ᵈᴿ(𝒪_P(1)) ^ t`. -/

/- Remark 50.14.2 (4): on the `t`-th summand, the derived projective-bundle map is
shifted pullback followed by the pushed action of `c₁ᵈᴿ(𝒪_P(1)) ^ t`. -/

/- Remark 50.14.2 (5): the canonical pullback together with the restriction to the
positive summands is an isomorphism. -/

/- Remark 50.14.2 (6): multiplication by `c₁ᵈᴿ(𝒪_P(1))` intertwines the
restrictions to `K` and `M` under the canonical identification `K ≅ M[2]`. -/

end ProjectiveBundle
end AlgebraicGeometry.Scheme.DeRham
