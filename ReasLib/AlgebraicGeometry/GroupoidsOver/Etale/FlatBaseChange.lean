/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.Tactic.MkIffOfInductiveProp
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module.Comparison

/-!
# Flat base change for étale modules on an algebraic stack

An étale `𝒪_X`-module on an algebraic stack has the flat base change property
when the comparison `c_φ : f_small^*(F|_{U'_étale}) ⟶ F|_{U_étale}` is an
isomorphism whenever `φ : x ⟶ x'` lies over a flat morphism of schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty
open RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

end AlgebraicGeometry.GroupoidsOver
