/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Dedekind
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Set
open AlgebraicGeometry
open scoped Classical

noncomputable section

universe u

/-
Lemma 42.63.2: for a pure one-dimensional locally Dedekind base `S` and a
scheme `X` locally of finite type over `S`, capping with `[S]₁` canonically
identifies degree-`p` bivariant classes for `X ⟶ S` with `CH_(1 - p)(X)`.
The explicit pure-dimension-one hypothesis records the intended setup needed
for the degree-one fundamental-class identification; the literal Dedekind-domain
wording also permits fields, where this degree shift is not the stated one.
-/

