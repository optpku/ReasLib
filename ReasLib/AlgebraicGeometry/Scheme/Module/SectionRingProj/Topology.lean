/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import ReasLib.AlgebraicGeometry.Scheme.Module.GradedSections.Localization.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.NonvanishingOpen.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Module.SectionRingProj

/-!
# Topology of morphisms to projective spectra of section rings

The canonical basic-open description of a morphism to the projective spectrum of an invertible
module's section ring implies quasi-compactness and dominance on a quasi-compact scheme.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

namespace GradedSections

end GradedSections

namespace IsSectionRingProjMap

variable {L : X.Modules} 

end IsSectionRingProjMap

end AlgebraicGeometry.Scheme.Modules
