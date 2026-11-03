/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Groupoid.Prorepresentable

/-!
# Prorepresentable groupoids in functors on the base category

A groupoid in functors on `ArtinianLocalAlgCat` is prorepresentable when it is
isomorphic to the restriction of a representable groupoid in functors on
`CompleteLocalAlgCat`.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u

