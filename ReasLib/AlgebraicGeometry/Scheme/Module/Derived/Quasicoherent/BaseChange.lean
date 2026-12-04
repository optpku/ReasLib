/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.BaseChange.TorIndependence
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Adjunction

/-!
# Derived base change and quasicoherent cohomology

This module reexports the scheme-theoretic Tor-independent base change interface
and the restriction of the derived pullback–pushforward adjunction to complexes
with quasicoherent cohomology.
-/

public section

open AlgebraicGeometry CategoryTheory
open Scheme.Hom RingedSite.Hom.DerivedAdjunction

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh.BaseChange

variable {X' X Y' Y : Scheme.{u}}

end AlgebraicGeometry.Scheme.DerivedQCoh.BaseChange
