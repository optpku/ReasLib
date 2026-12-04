/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.BaseChange.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.BaseChange.TorIndependence
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.InternalHom.Finiteness
public import ReasLib.RingTheory.RingHom.TorDimension

/-!
# Background for Tor-independent base change of derived internal Hom

This module collects the internal Hom comparison for base change, derived
base change under Tor independence, and finiteness for derived internal Hom.
It also re-exports Tor dimension for ring maps, expressed by uniform
vanishing of higher Tor against modules over the source ring.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.TStructure
open RingedSpace.ModuleDerived RingedSite.Hom Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.TorIndependentBaseChange.InternalHom

end AlgebraicGeometry.Scheme.TorIndependentBaseChange.InternalHom
