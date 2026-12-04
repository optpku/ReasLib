/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Support
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Support
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ClosedImmersion.Complement

/-!
# Support of modules on schemes and their étale sites

This module gathers results on cohomology with support for modules on schemes and on
support for modules on the étale site. It also re-exports the open complement of a
closed immersion and the criterion for a morphism to be an isomorphism over that complement.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AssociatedModule

end AlgebraicGeometry.Scheme.AssociatedModule
