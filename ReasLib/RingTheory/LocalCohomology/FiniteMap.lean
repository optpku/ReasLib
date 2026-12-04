/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalCohomology.Cutoff
public import ReasLib.RingTheory.Catenary.Universally


/-!
# Local cohomology cutoffs and universal catenarity

This module re-exports the local cohomology cutoff for finite modules and the theory of
universally catenary rings. The cutoff is the infimum of depth-plus-dimension values taken
over inclusions of primes from outside the closed set defined by the supporting ideal to
inside it. Universal catenarity ensures that every finite type algebra over the base ring
is catenary.
-/

@[expose] public section

universe u v w

namespace Module.LocalCohomology

end Module.LocalCohomology
