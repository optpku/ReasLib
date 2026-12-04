/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.RigEtale
public import ReasLib.Algebra.Category.CommAlgCat.TopologicallyFiniteType.BaseChange
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import ReasLib.RingTheory.Topology.Noetherian.BaseChange

/-!
# Imports for base change of rig-étale maps

This module re-exports rig-étale algebras and continuous maps, defined by the
vanishing of the homology of the completed naive cotangent complex in degrees
zero and one after inverting the ideal of definition locally. It also re-exports
base-change results for topologically finite type algebras and Noetherian
topological rings, together with the basic theory of prime spectra.
-/

@[expose] public section

universe u

open Algebra.TopologicallyFiniteType

namespace Algebra.RigEtale

end Algebra.RigEtale

namespace TopologicalRing.Noetherian

end TopologicalRing.Noetherian
