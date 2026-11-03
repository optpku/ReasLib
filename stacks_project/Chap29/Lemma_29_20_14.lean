/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.Fiber
import StacksCheckRecall

open CategoryTheory

universe u

/- Lemma 29.20.14: if `f : X ⟶ S` is a morphism of schemes of finite type and `s : S`, then
there are only finitely many points of `X` lying over `s` at which `f` is quasi-finite. -/

