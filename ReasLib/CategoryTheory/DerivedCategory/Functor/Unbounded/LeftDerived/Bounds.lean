/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Unbounded.Acyclic.Left
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Homology
public import ReasLib.CategoryTheory.Triangulated.TStructure.Functor
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounds for Unbounded Left Derived Functors

This is the bounded-above dual of the right-derived bounds API.  It is stated for an arbitrary
realization of the left-derived universal property, while finite homological dimension is
measured by the canonical bounded-above derived degree.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.Functor.LeftDerived.Homotopy

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
  (F : A ⥤ B) [F.Additive]
  (LF : DerivedCategory A ⥤ DerivedCategory B)
  (ε : (DerivedCategory.Qh : HomotopyCategory A (up ℤ) ⥤ DerivedCategory A) ⋙ LF ⟶
    Functor.Homotopy.toDerived F)
  [hLF : LF.IsLeftDerivedFunctor ε (HomotopyCategory.quasiIso A (up ℤ))]

include hLF

namespace TruncGE

end TruncGE

end CategoryTheory.Functor.LeftDerived.Homotopy

namespace CategoryTheory.Functor.LeftAcyclic.Unbounded

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteColimits F]
  
  (LF : DerivedCategory A ⥤ DerivedCategory B)
  (ε : (DerivedCategory.Qh : HomotopyCategory A (up ℤ) ⥤ DerivedCategory A) ⋙ LF ⟶
    Functor.Homotopy.toDerived F)
  [hLF : LF.IsLeftDerivedFunctor ε (HomotopyCategory.quasiIso A (up ℤ))]

namespace Vanishes

namespace TruncLE

end TruncLE

end Vanishes

end CategoryTheory.Functor.LeftAcyclic.Unbounded
