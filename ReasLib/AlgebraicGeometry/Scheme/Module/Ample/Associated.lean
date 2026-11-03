/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample
public import ReasLib.AlgebraicGeometry.Scheme.Module.GradedSections.Associated

/-!
# Associated twisted-section sheaves for ample modules

For the projective-spectrum morphism determined by an ample invertible module, the sheaf
associated to the full twisted-section module pulls back naturally to the original
quasi-coherent module.  The comparison is normalized by its degree-zero map on global sections.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.IsSectionRingProjMap

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules.IsSectionRingProjMap
