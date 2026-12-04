/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.SheafyTrace
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Pushforward

/-!
# Derived trace and global sections

This module brings together the sheaf-level trace interface for derived
pushforward of complexes with quasicoherent cohomology and the
change-of-space map on unbounded derived global sections induced by a
morphism into a direct image.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.MonoidalClosed
open CategoryTheory.Functor.LaxMonoidal
open RingedSpace.Module.Derived
open RingedSpace.Module.Derived.GlobalSections

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable [compactSpaceX : CompactSpace X] [quasiSeparatedSpaceX : QuasiSeparatedSpace X]
variable [quasiSeparatedSpaceY : QuasiSeparatedSpace Y]

end AlgebraicGeometry.Scheme.DerivedQCoh
