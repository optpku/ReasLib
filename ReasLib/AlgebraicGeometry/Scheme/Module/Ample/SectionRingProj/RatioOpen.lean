/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.RatioOpen
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.SectionRingProj

/-!
# Ample section-ring morphisms and ratio opens

The section-ring morphism of an ample invertible module lands in the degree-one ratio open,
where its canonical comparisons with the integral tensor powers are isomorphisms.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.IsSectionRingProjMap

variable {X : Scheme.{u}} {L : X.Modules}  

end AlgebraicGeometry.Scheme.Modules.IsSectionRingProjMap
