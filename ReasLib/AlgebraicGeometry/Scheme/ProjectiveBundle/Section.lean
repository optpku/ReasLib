/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Sections

/-!
# Sections of projective bundles

This leaf specializes the universal projective-bundle quotient correspondence to the identity
morphism of the base scheme.  A representation is always an explicit argument, so the quotient
data cannot change with instance search.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProjectiveBundle

variable {X P : Scheme.{u}} {ℰ : X.Modules}

end AlgebraicGeometry.Scheme.ProjectiveBundle
