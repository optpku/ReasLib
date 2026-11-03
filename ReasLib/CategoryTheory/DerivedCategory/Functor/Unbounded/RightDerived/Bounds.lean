/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Unbounded.Acyclic.Right
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Homology
public import ReasLib.CategoryTheory.Triangulated.TStructure.Functor
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounds for Unbounded Right Derived Functors

The statements are formulated for any realization of the right-derived universal property.
The lower bound is intrinsic to right derivation; the upper bound uses finite cohomological
dimension expressed through the canonical bounded-below derived degree.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.Functor.RightDerived.Homotopy

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
  (F : A ⥤ B) [F.Additive]
  (RF : DerivedCategory A ⥤ DerivedCategory B)
  (η : Functor.Homotopy.toDerived F ⟶
    (DerivedCategory.Qh : HomotopyCategory A (up ℤ) ⥤ DerivedCategory A) ⋙ RF)
  [hRF : RF.IsRightDerivedFunctor η (HomotopyCategory.quasiIso A (up ℤ))]

include hRF

namespace TruncLE

end TruncLE

end CategoryTheory.Functor.RightDerived.Homotopy

namespace CategoryTheory.Functor.RightAcyclic.Unbounded

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
  [(RightAcyclic.Bounded F).HasMonoEmbedding]
  (RF : DerivedCategory A ⥤ DerivedCategory B)
  (η : Functor.Homotopy.toDerived F ⟶
    (DerivedCategory.Qh : HomotopyCategory A (up ℤ) ⥤ DerivedCategory A) ⋙ RF)
  [hRF : RF.IsRightDerivedFunctor η (HomotopyCategory.quasiIso A (up ℤ))]

include hRF

namespace Vanishes

namespace TruncGE

end TruncGE

end Vanishes

end CategoryTheory.Functor.RightAcyclic.Unbounded
