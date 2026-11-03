/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.SmoothH0

/-!
# Smooth curves with universally trivial pushforward of 𝒪

There is an open substack `𝒞urves^{smooth, h0} ⊂ 𝒞urves` classifying smooth
families of curves with universally trivial `𝒪_S ⟶ f_* 𝒪_X`, equivalently
proper smooth schemes of dimension one over a field with `k = H⁰(X, 𝒪_X)`,
equivalently geometrically connected, equivalently geometrically integral,
equivalently becoming a smooth curve after base change to an algebraic
closure.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces.Curves

/- Lemma 109.16.3. Smooth families of curves with universally trivial
structure-sheaf pushforward and fibres of dimension one form an open substack,
with the following family and field-valued characterizations. -/

end AlgebraicGeometry.AlgebraicSpace.Spaces.Curves
