/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.CohenMacaulay

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 33.13.1 (1): let `X` be a locally Noetherian scheme over the field `k`, let `K / k`
be a finitely generated field extension, let `x ∈ X`, and let `x' ∈ X_{k'}` lie over `x`. Then
the local ring `𝒪_{X, x}` is Cohen-Macaulay if and only if the local ring
`𝒪_{X_{k'}, x'}` is Cohen-Macaulay. -/

/- Lemma 33.13.1 (2): if `X` is locally of finite type over the field `k`, then for any field
extension `K / k`, any `x ∈ X`, and any `x' ∈ X_{K}` lying over `x`, the local ring
`𝒪_{X, x}` is Cohen-Macaulay if and only if the local ring `𝒪_{X_{k'}, x'}` is
Cohen-Macaulay. -/

