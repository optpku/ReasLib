/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RegularAt.EtaleLocalRing
import StacksCheckRecall

/-!
# Regularity of étale local rings

An algebraic space is regular at a point if and only if the étale-site stalk at some,
equivalently any, geometric point over that point is a regular local ring.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

/- Lemma 66.25.3: let `S` be a scheme, let `X` be an algebraic space over `S`, and let `x`
be a point of `|X|`. The following are equivalent: `X` is regular at `x`; the étale local
ring `𝒪_{X, xbar}` is a regular local ring for some geometric point `xbar` lying over `x`;
and `𝒪_{X, xbar}` is a regular local ring for every geometric point `xbar` lying over `x`. -/

/- `X` is regular at `x` if and only if the étale local ring `𝒪_{X, xbar}` is a regular
local ring for some geometric point `xbar` lying over `x`. -/

/- `X` is regular at `x` if and only if the étale local ring `𝒪_{X, xbar}` is a regular
local ring for every geometric point `xbar` lying over `x`. -/

