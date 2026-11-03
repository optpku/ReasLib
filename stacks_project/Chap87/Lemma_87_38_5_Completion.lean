/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CompletionAlongSubspace

/-!
# Completion along a closed subspace

The shared owners supply the infinitesimal neighbourhoods, their completion in
fppf sheaves, and the canonical maps. Sections of the completion fppf-locally
factor through a neighbourhood, with its order allowed to vary over the cover.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace

universe u

attribute [instance] ClosedSubspace.isClosedImmersion

#check @ClosedSubspace.isClosedImmersion

/- The completion consists of sections that fppf-locally factor through some
infinitesimal neighbourhood. -/

