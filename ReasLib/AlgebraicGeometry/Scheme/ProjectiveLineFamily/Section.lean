/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line.RelativeSection
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveLineFamily

/-!
# Sections of projective-line families

This file defines the structure morphism and the canonical zero and infinity sections of
`X ×ₛ ℙ¹ₛ`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveLineFamily

/-- The structure morphism from `X ×ₛ ℙ¹ₛ` to `S`. -/
abbrev toBase {S : Scheme.{u}} (X : Over S) : space X ⟶ S :=
  pullback.fst X.hom (ProjectiveSpace.toBase 1 S) ≫ X.hom

/-- The family structure morphism is the first projection followed by `X ⟶ S`. -/
theorem toBase_def {S : Scheme.{u}} (X : Over S) :
    toBase X = pullback.fst X.hom (ProjectiveSpace.toBase 1 S) ≫ X.hom := rfl

end AlgebraicGeometry.ProjectiveLineFamily
