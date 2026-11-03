/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.SerreQuotient
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Closure
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.CategoryTheory.Pretriangulated.Functor.Localization
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Derived Functors of Serre Quotients

The quotient functor of a Serre class is exact, hence acts on cochain complexes and derived
categories.  This leaf owns the essential-surjectivity interfaces at both levels.  The complex
level is the primitive lifting statement; the derived level is its localization bridge.
-/

open CategoryTheory
open CategoryTheory.ObjectProperty
open CategoryTheory.ObjectProperty.SerreClassLocalization
open ComplexShape

noncomputable section

universe wA wQ vA vQ uA

namespace CategoryTheory.ObjectProperty.SerreClassLocalization

variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable (P : ObjectProperty A) [P.IsSerreClass]

namespace Cochain.Quotient

end Cochain.Quotient

variable [HasDerivedCategory.{wA} A]
variable [HasDerivedCategory.{wQ} P.isoModSerre.Localization]

namespace Derived.Quotient

end Derived.Quotient

end CategoryTheory.ObjectProperty.SerreClassLocalization

namespace CategoryTheory.ObjectProperty.SerreClassLocalization.Derived.Quotient

open CategoryTheory.Limits

variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable (P : ObjectProperty A) [P.IsSerreClass]
variable [HasDerivedCategory.{wA} A]
variable [HasDerivedCategory.{wQ} P.isoModSerre.Localization]

namespace Kernel

end Kernel

end CategoryTheory.ObjectProperty.SerreClassLocalization.Derived.Quotient
