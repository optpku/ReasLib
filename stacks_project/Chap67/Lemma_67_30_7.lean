/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat.Submersive

/-!
# Flat quasi-compact surjective morphisms are universally submersive

A flat, quasi-compact, surjective morphism of algebraic spaces is a quotient
map on underlying point spaces, hence submersive and in fact universally
submersive.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry

universe u

open AlgebraicGeometry.AlgebraicSpace

/- Lemma 67.30.7: Let `S` be a scheme. Let `f : X ⟶ Y` be a flat, quasi-compact,
surjective morphism of algebraic spaces over `S`. A subset `T ⊆ Points Y` is
open (resp. closed) if and only if `Points.map f ⁻¹' T` is open (resp. closed)
in `Points X`. In other words `f` is submersive, and in fact universally
submersive. -/

