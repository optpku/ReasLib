/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.OpenComplement
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ZeroScheme
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Pullback
public import ReasLib.AlgebraicGeometry.ChowGroup.Localization
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveLineFamily.Section
public import ReasLib.AlgebraicGeometry.BivariantClass.FlatPullback
public import ReasLib.AlgebraicGeometry.BivariantClass.ZeroScheme
public import ReasLib.AlgebraicGeometry.ChowCohomology
public import ReasLib.AlgebraicGeometry.BivariantClass.Cospan.ProperPushforward

/-!
# The boundary at infinity in a relative projective line

For a scheme `X` over `S`, `ambientInfinityDivisor` pulls back the infinity
divisor on the relative projective line along
`X ×ₛ ℙ¹ₛ ⟶ ℙ¹ₛ`. Its open complement `affinePart` is the relative affine
line over `X`. The abbreviation `compactification` regards a scheme mapping
to the projective-line family as an object over `S` by composition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass.GysinAtInfinity

/-- The infinity divisor on the relative projective-line family `X ×ₛ ℙ¹ₛ`. -/
noncomputable def ambientInfinityDivisor {S : Scheme.{u}} (X : Over S) :
    (ProjectiveLineFamily.space X).IdealSheafData :=
  (ProjectiveLine.Relative.infinityDivisor S).comap
    (pullback.snd X.hom (ProjectiveSpace.toBase 1 S))

/-- The affine-line part of `X ×ₛ ℙ¹ₛ`, obtained by removing the infinity divisor. -/
def affinePart {S : Scheme.{u}} (X : Over S) : (ProjectiveLineFamily.space X).Opens :=
  (ambientInfinityDivisor X).openComplement

/-- The scheme `W`, regarded over `S` through `b : W ⟶ X ×ₛ ℙ¹ₛ`. -/
abbrev compactification {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) : Over S :=
  Over.mk (b ≫ ProjectiveLineFamily.toBase X)

end AlgebraicGeometry.BivariantClass.GysinAtInfinity

namespace AlgebraicGeometry.BivariantClass

namespace GysinAtInfinity

end GysinAtInfinity

end AlgebraicGeometry.BivariantClass
