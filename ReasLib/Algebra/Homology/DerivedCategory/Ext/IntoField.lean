/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction.Single
public import ReasLib.CategoryTheory.DerivedCategory.Ext.TStructure
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Adjunction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ext groups into a field via homology of derived scalar extension

For a ring map `σ : A →+* k` with `k` a field and `E` in `D⁻(ModuleCat A)`,
the groups `Ext^i_A(E, k)` are identified with
`Hom_k(H^{-i}(E ⊗^L k), k)` by a canonical comparison on derived categories.
-/

@[expose] public section

open CategoryTheory
open DerivedCategory
open DerivedCategory.ShiftedHom.Boundary

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.Ext

variable {A k : Type u} [CommRing A] [Field k]

/-- The derived Ext group `Ext^i_A(E, k)`, realized as shifted morphisms in
`D(ModuleCat A)` from `E` into the restriction of scalars of `k` placed in
degree `0`. -/
abbrev extIntoField (σ : A →+* k) (E : Minus (ModuleCat.{u} A)) (i : ℤ) :=
  ShiftedHom (Minus.ι.obj E)
    ((singleFunctor (ModuleCat A) 0).obj
      ((ModuleCat.restrictScalars σ).obj (ModuleCat.of k k))) i

end CategoryTheory.DerivedCategory.Ext
