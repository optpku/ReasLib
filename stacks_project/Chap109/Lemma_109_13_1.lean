/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.LocalCompleteIntersection
import StacksCheckRecall

/-!
# Local complete intersection curves

There is an open substack 𝒞urves^{lci} ⊂ 𝒞urves classifying local complete
intersection families of curves, equivalently proper local complete intersection
schemes of dimension at most one over a field.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace
namespace Spaces
namespace Curves

/- Lemma 109.13.1 (1): given a family of curves `X ⟶ S`, the classifying
morphism `S ⟶ 𝒞urves` factors through `𝒞urves^{lci}` if and only if `X ⟶ S`
is a local complete intersection morphism if and only if `X ⟶ S` is syntomic. -/

/- Lemma 109.13.1 (2): given a scheme `X` proper over a field `k` with
dimension at most one, the classifying morphism `Spec k ⟶ 𝒞urves` factors
through `𝒞urves^{lci}` if and only if `X` is a local complete intersection
over `k`. -/

/- The open-substack assertion is represented on every family's base by an
open whose universal property holds under arbitrary scheme base change. -/

end Curves
end Spaces
end AlgebraicGeometry.AlgebraicSpace
