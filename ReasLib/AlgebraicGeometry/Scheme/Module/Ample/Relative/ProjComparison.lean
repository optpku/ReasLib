/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Relative.Characterization
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.SectionRingProj.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Separated

/-!
# Canonical relative projective comparison

This module bundles a chosen full-source canonical comparison from a scheme carrying a
relatively ample module to the relative projective spectrum of its pushed-forward tensor powers.
-/

@[expose] public section

open CategoryTheory Opposite
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

namespace CanonicalRelativeProjComparison

variable {X S : Scheme.{u}} {f : X ⟶ S} {L : X.Modules} 

end CanonicalRelativeProjComparison

end AlgebraicGeometry
