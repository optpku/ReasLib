/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.FiniteComponents
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum
public import ReasLib.RingTheory.Henselian.StrictHenselization
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.Topology.NoetherianSpace

/-!
# Imports for finite étale covers of punctured spectra

This module brings together finite étale covers, the open complement of the closed
point of a local spectrum, and strict Henselizations of local rings. It also
re-exports finiteness of irreducible components on quasi-compact opens of locally
Noetherian schemes, quasi-compact morphisms, and Noetherian topology.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace

universe u v

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
