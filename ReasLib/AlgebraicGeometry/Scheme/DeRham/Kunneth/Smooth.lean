/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded.ExtendNat
public import ReasLib.Algebra.Homology.CochainComplex.Nat.Bounded
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Kunneth.Complex
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Differentials
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatOver

/-!
# Smooth de Rham Künneth imports

This module re-exports the de Rham Künneth complex imports, the differential
sheaves of smooth morphisms, and relative flatness of module sheaves. It also
brings in boundedness and extension of nonnegative cochain complexes to integer
degrees for use with derived tensor products.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.Kunneth

variable {S X : Scheme.{u}}

end AlgebraicGeometry.Scheme.DeRham.Kunneth
