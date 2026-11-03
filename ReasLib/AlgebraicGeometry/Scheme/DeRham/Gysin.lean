/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorUnit
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.Wedge
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.PrincipalOpen.LocalCohomology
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
