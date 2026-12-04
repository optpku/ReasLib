/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.DerivedPushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Pushforward.StructureSheaf.FiniteEtale

/-!
# Structure sheaf pushforward in relative de Rham theory

This module re-exports the direct image square for de Rham coefficients
and the derived structure sheaf pushforward interface for finite étale
morphisms. The latter brings in relative spectra and the underlying modules
of quasicoherent algebras.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.DerivedPushforward

end AlgebraicGeometry.Scheme.DeRham.DerivedPushforward
