/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat.Blowup
import StacksCheckRecall

/-!
# Flattening morphisms of algebraic spaces by admissible blowups

A finite-type quasi-separated morphism of algebraic spaces that is flat and
locally of finite presentation over a quasi-compact open of a qcqs base becomes
flat and of finite presentation after a `U`-admissible blowup, on the strict
transform.
-/

@[expose]
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

/- Lemma 76.39.1: Let `S` be a scheme. Let `f : X ⟶ B` be a morphism of
algebraic spaces over `S`. Let `U ⊂ B` be an open subspace. Assume `B` is
quasi-compact and quasi-separated, `U` is quasi-compact, `f : X ⟶ B` is of
finite type and quasi-separated, and `f⁻¹(U) ⟶ U` is flat and locally of
finite presentation. Then there exists a `U`-admissible blowup `B' ⟶ B` such
that the strict transform `X'` of `X` is flat and of finite presentation over
`B'`. -/

