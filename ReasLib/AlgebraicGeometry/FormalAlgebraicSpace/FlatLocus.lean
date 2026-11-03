/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.NoetherianAtlas
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.ClosedImmersion
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.FormalSpectrum.CompleteDVR
public import ReasLib.AlgebraicGeometry.FormalSpectrum.AlgebraMap
public import Mathlib.AlgebraicGeometry.AffineScheme
public import ReasLib.AlgebraicGeometry.FormalSpace.AdicBaseMap
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.IdealPower.TorsionIdeal
public import ReasLib.RingTheory.Completion.LocalRing

/-!
# Flat locus of a locally Noetherian formal algebraic space over a complete DVR

On each Noetherian affine étale chart `U`, presented by an adic Noetherian
ring `B` with ideal of definition `I`, the closed formal subspace is the sheafy
`Spf` of `B' := B ⧸ π-power torsion`, with ideal of definition the image of
`I`. Equivalently it is the subfunctor of `U` of sections that fppf-locally
factor through `Spec(B / (t + I^{n+1}))`, where `t ⊂ B` is `m_A`-power torsion
for the continuous `A`-algebra structure induced by `U ⟶ X ⟶ spf A`. These
immersions are glued as the fppf sheaf image of their coproduct in `X`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace
open IsLocalRing Opposite TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

end AlgebraicGeometry.FormalAlgebraicSpace
