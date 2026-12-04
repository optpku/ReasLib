/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RelativeDualizing.Diagonal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RelativeDualizing
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RelativeDualizing.Rigidity
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.ClosedImmersion.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.ClosedImmersion.InternalHom

/-!
# The diagonal and duality for proper flat morphisms

This module collects the diagonal into the top open of the fiber
product with the relative dualizing and rigidity interfaces. It also
reexports the derived internal-Hom comparison for closed immersions
and its bounded-below formulation in terms of derived coextension
on affine schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.RingedSpace.ModuleDerived.KFlat
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeDualizingComplex

section

variable {X S : Scheme.{u}} (f : X ⟶ S)
variable [CompactSpace S] [QuasiSeparatedSpace S]
variable [IsProper f] [Flat f] [Scheme.Hom.FinitePresentation f]

variable [MonoidalCategory
  (RingedSpace.ModuleDerived (⊤ : (pullback f f).Opens).toScheme.toRingedSpace)]

variable (H : MonoidalClosed
  (RingedSpace.ModuleDerived (⊤ : (pullback f f).Opens).toScheme.toRingedSpace))
variable (a : DerivedQCoh S ⥤ DerivedQCoh X)

variable (c : DerivedQCoh (⊤ : (pullback f f).Opens).toScheme ⥤ DerivedQCoh X)

end

end AlgebraicGeometry.Scheme.RelativeDualizingComplex
