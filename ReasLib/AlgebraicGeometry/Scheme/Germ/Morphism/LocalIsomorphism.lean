/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Germ.Category

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Germ.Hom

/-! ## Scheme-level base changes

In the definition preceding Stacks Tag 02YF, the fibre products are formed in the category of
schemes.  A germ morphism is only represented on a neighbourhood, so the representatives of the
source and
base maps are part of the data.  The point of the scheme-theoretic pullback is also part of the
data: a pair of points of a fibre product does not determine a point without choosing a prime of
the tensor product of residue fields.  The two base representatives may use different open
neighbourhoods of the same distinguished point; their projections still land in the same base
germ.  Shrinking any representative is permitted by the equality with its given germ morphism.
-/

namespace SchemePullbackGerm

end SchemePullbackGerm

namespace BaseLocalIso

end BaseLocalIso

namespace IsLocallyOnBaseIsomorphic

end IsLocallyOnBaseIsomorphic

end AlgebraicGeometry.Scheme.Germ.Hom
