/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.DerivedPushforward

@[expose] public section

open CategoryTheory ComplexShape
open AlgebraicGeometry
open RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

/-- Compatibility name for the canonical direct-image coefficient square. -/
noncomputable abbrev pushforwardSquare {X S : Scheme.{u}} (f : X ⟶ S) :=
  DerivedPushforward.pushforwardSquare f

end AlgebraicGeometry.Scheme.DeRham
