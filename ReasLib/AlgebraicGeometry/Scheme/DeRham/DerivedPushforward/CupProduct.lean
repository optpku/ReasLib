/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TensorProduct
public import ReasLib.Algebra.Homology.ComplexShapeSigns.Nat
public import ReasLib.Algebra.Homology.Embedding.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.DeRham
public import ReasLib.RingTheory.Kaehler.DeRham.Wedge
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DeRham
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationMonoidal
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Component
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.Map
public import Mathlib.AlgebraicGeometry.Scheme
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.DerivedPushforward
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Algebra
public import ReasLib.CategoryTheory.GradedObject.Monoid
public import ReasLib.Algebra.Homology.HomotopyCategory.Monoidal
public import ReasLib.CategoryTheory.Sites.GlobalSections.Terminal
public import ReasLib.CategoryTheory.Limits.ChangeOfIndex
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Restriction
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Coefficient sheafed squares for derived de Rham cup products

`coefficientSheafedSquare` sends a commutative square of schemes to a commutative
square of their underlying sheafed spaces. This supplies the square of coefficient
spaces used with derived direct images and their monoidal structure.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open RingedSite.Hom
open RingedSite.Hom.ModuleSections

-- Pin the existing coefficient-module derived category used by ModuleDerived and Qh.

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.DerivedPushforward

variable {X Y S T : Scheme.{u}} (f : X ⟶ Y) (p : X ⟶ S)
  (q : Y ⟶ T) (h : S ⟶ T) (sq : CommSq f p q h)

/-- The commutative square of coefficient sheafed spaces induced by a square of schemes. -/
noncomputable abbrev coefficientSheafedSquare :
    CommSq f.toLRSHom.toShHom p.toLRSHom.toShHom
      q.toLRSHom.toShHom h.toLRSHom.toShHom :=
  sq.map (Scheme.forgetToLocallyRingedSpace ⋙
    LocallyRingedSpace.forgetToSheafedSpace)

end AlgebraicGeometry.Scheme.DeRham.DerivedPushforward
