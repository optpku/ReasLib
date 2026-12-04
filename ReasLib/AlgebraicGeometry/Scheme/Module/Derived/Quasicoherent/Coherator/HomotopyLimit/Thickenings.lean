/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Coherator.HomotopyLimit.Connectivity
public import ReasLib.AlgebraicGeometry.Scheme.Module.FormalSystem
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Topology

/-!
# Derived coherator interfaces for systems of thickenings

This module gathers homotopy-limit tools for the derived coherator and the
formal-system interface for compatible scheme stages and flat, finitely
presented module sheaves with proper support. It also re-exports restricted
pushforward on quasi-coherent modules and the transfer of quasi-compactness
and quasi-separatedness along finitely presented morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory.TStructure

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

end AlgebraicGeometry.Scheme.DerivedQCoh
