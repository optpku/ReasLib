/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Monomorphism
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 41.7.1: For a scheme morphism `f : X ⟶ S`, the conditions that `f` is
unramified and a monomorphism, unramified and universally injective, locally of finite type
and a monomorphism, universally injective and formally unramified of local finite type, or
of local finite type with every fiber empty or canonically isomorphic to `Spec κ(s)`, are
equivalent. -/

