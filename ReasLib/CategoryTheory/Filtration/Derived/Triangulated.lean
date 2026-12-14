/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.Quotient
public import ReasLib.CategoryTheory.Filtration.Derived.AssociatedGraded
public import ReasLib.CategoryTheory.Filtration.Complex.FiniteAcyclic
public import ReasLib.CategoryTheory.Filtration.Complex.FiniteHomology
public import ReasLib.CategoryTheory.MorphismProperty.SaturatedMultiplicativeSystem
public import ReasLib.CategoryTheory.Pretriangulated.Functor.Localization.Lift
public import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
public import Mathlib.CategoryTheory.Localization.Triangulated
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Triangulated Finite Filtered Derived Categories

The quotient data lives in `Derived.Quotient`.  This leaf adds the independent additive and
triangulated enhancement: finite filtered objects are additive with binary biproducts, and the
remaining assertions that filtered quasi-isomorphisms admit Verdier calculus are Prop-valued
proof obligations.  This separation keeps the canonical localization carrier free of those
proof debts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C] [Abelian C]

namespace Acyclic

end Acyclic

namespace QuasiIso

end QuasiIso

namespace Quotient

namespace Category

end Category

namespace Functor

end Functor

end Quotient

namespace AssociatedGraded

variable [HasDerivedCategory (GradedObject ℤ C)]

namespace Homotopy

end Homotopy

namespace Lift

end Lift

namespace FacIso

end FacIso

end AssociatedGraded

namespace GradedPiece

variable [HasDerivedCategory C] [HasDerivedCategory (GradedObject ℤ C)]

namespace Homotopy

/-- Each finite associated-graded-piece homotopy-to-derived functor commutes with shifts. -/
@[stacks 05S3 "finite filtered derived graded piece"]
noncomputable instance commShift (p : ℤ) :
    (GradedPiece.homotopy C p).CommShift ℤ :=
  Functor.CommShift.ofIso (GradedPiece.compIso C p) ℤ

/-- The comparison from derived associated graded to a derived graded piece commutes with shifts. -/
@[stacks 05S3 "finite filtered derived graded piece"]
noncomputable instance compIsoCommShift (p : ℤ) :
    NatTrans.CommShift (GradedPiece.compIso C p).hom ℤ :=
  Functor.CommShift.ofIso_compatibility (GradedPiece.compIso C p) ℤ

end Homotopy

namespace Lift

end Lift

namespace FacIso

end FacIso

end GradedPiece

end CategoryTheory.DecreasingFilteredObject.FiniteDerived
