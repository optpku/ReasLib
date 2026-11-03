/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FlatOver.Blowup
import StacksCheckRecall

/-!
# Flattening modules by admissible blowups of algebraic spaces

A finite-type quasicoherent module on a quasi-compact algebraic space locally of
finite presentation over a qcqs algebraic space, which is finitely presented and
flat over a quasi-compact open of the base, becomes finitely presented and flat
after a `U`-admissible blowup, on the strict transform.
-/

@[expose]
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Theorem 76.38.2: Let `S` be a scheme. Let `B` be a quasi-compact and
quasi-separated algebraic space over `S`. Let `X` be an algebraic space over `B`.
Let `F` be a quasi-coherent module on `X`. Let `U ⊂ B` be a quasi-compact open
subspace. Assume `X` is quasi-compact, `X` is locally of finite presentation over
`B`, `F` is a module of finite type, `F_U` is of finite presentation, and `F_U` is
flat over `U`. Then there exists a `U`-admissible blowup `B' ⟶ B` such that the
strict transform `F'` of `F` is an `𝒪_{X ×_B B'}`-module of finite presentation
and flat over `B'`. -/

end AlgebraicGeometry.AlgebraicSpace
