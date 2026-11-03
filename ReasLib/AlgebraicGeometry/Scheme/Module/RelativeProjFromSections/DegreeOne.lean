/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeProjFromSections

/-!
# Degree-one maps from relative projective section data

This module records when a multiplicative section homomorphism admits an epic degree-one map
from the pulled-back degree-one piece to its underlying invertible module.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeProjTwist.Hom

variable {S X : Scheme.{u}} {f : X ⟶ S} {L : X.Modules}

variable {𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf}

end AlgebraicGeometry.Scheme.RelativeProjTwist.Hom
