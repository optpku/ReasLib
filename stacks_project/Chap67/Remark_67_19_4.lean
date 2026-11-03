/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversallyInjective.Separated
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineLineInvolution.SquareMorphism
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.AlgebraicSpace.AffineLineInvolution

universe u

/- Remark 67.19.4 (1): a universally injective morphism of schemes is separated,
see Morphisms, Lemma 29.10.3. -/
@[stacks 05VS] #check
  (@AlgebraicGeometry.universallyInjective_isSeparated :
    ∀ {X S : AlgebraicGeometry.Scheme.{u}} {f : X ⟶ S}
      [AlgebraicGeometry.UniversallyInjective f], AlgebraicGeometry.IsSeparated f)

/- Remark 67.19.4 (2): the algebraic space `X = 𝔸¹_k / {x ∼ -x | x ≠ 0}` of
Spaces, Example 65.14.1 comes equipped with a morphism `toAffineLine : X ⟶ 𝔸¹_k`
which maps the point with coordinate `x` to the point with coordinate `x²`. -/

/- Remark 67.19.4 (3): `toAffineLine` is an isomorphism away from `0`. -/

/- Remark 67.19.4 (4): there is a unique point of `X` lying above `0`. -/

/- Remark 67.19.4 (5): `toAffineLine` is a universally injective morphism of
algebraic spaces. -/

/- Remark 67.19.4 (6): `toAffineLine` is not separated, since `X` is not
separated. -/

