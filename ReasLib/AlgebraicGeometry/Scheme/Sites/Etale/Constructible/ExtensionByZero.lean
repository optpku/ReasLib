/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Extension-by-zero tools for constructible étale sheaves

This module re-exports constructible étale sheaves and the site restriction and
sheafification setup used for extension by zero along étale morphisms. It also
makes constant sheaves, sheafified representables, and module finiteness available.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u w

namespace AlgebraicGeometry.Scheme

variable {U X : Scheme.{u}} (j : U ⟶ X)
variable [CompactSpace U] [QuasiSeparatedSpace U]
variable [CompactSpace X] [QuasiSeparatedSpace X]
variable [Etale j]

end AlgebraicGeometry.Scheme
