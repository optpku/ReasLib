/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.Projective.Characterizations
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.Data.List.TFAE

/-!
# Projective objects, projective dimension, and Ext

This module re-exports categorical projectivity and Mathlib's projective dimension
theory, including its connection with vanishing of higher `Ext` groups in abelian
categories. It also re-exports list-based statements of equivalence via `List.TFAE`.
-/

@[expose] public section

open CategoryTheory.Abelian
open CategoryTheory.Abelian.Ext
open CategoryTheory.Limits

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

end CategoryTheory
