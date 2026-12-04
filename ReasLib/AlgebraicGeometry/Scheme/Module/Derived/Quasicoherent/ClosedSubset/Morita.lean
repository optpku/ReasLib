/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Morita
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.ClosedSubset.Perfect.Generation

/-!
# Derived Morita theory and closed support

This module brings together the interfaces for derived Morita theory and for
studying generation with closed support. It re-exports derived categories of
modules over differential graded algebras, linear triangulated equivalences,
and tools involving perfect objects with prescribed support.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh.SupportedOn

end AlgebraicGeometry.Scheme.DerivedQCoh.SupportedOn
