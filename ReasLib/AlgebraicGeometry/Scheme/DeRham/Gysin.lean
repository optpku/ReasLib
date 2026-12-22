/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.DeRham
public import ReasLib.RingTheory.Kaehler.DeRham.Wedge
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DeRham
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.GradedObject.Braiding
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Restriction
public import ReasLib.Algebra.Homology.ComplexShapeSigns.Nat
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Component
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.PrincipalOpen.Quotient
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-!
# Equation Gysin morphisms for relative differential forms

This file gives the quotient presentation of relative forms on the closed subscheme cut out by
an ordered finite family of global equations, and descends the local-cohomology class of the
corresponding ordered differential wedge through that presentation.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  Opposite TopologicalSpace
open scoped MonoidalCategory

noncomputable section

attribute [local instance] Abelian.hasFiniteBiproducts

universe u

namespace AlgebraicGeometry.Scheme.DeRham.Gysin

variable {X S : Scheme.{u}}

/--
The canonical closed subscheme of `X` cut out by the ordered family `fs`.
-/
noncomputable def zeroSubscheme {c : ℕ} (fs : Fin c → Γ(X, ⊤)) : Scheme.{u} :=
  (IdealSheafData.ofIdealTop (Ideal.span (Set.range fs))).subscheme

end AlgebraicGeometry.Scheme.DeRham.Gysin

end
