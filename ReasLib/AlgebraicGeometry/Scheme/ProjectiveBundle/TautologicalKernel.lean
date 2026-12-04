/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.Basic

/-!
# Imports for the tautological kernel on a projective bundle

This module reexports projective bundle models, with their universal property
in terms of invertible quotients of pullbacks. It also exposes finite local
freeness and fixed-rank predicates for modules on schemes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProjectiveBundle

variable {X P : Scheme.{u}} {E : X.Modules}

end AlgebraicGeometry.Scheme.ProjectiveBundle
