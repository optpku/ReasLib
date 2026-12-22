/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.CategoryTheory.Retract
public import ReasLib.Algebra.Category.ModuleCat.Pure
public import ReasLib.Algebra.Homology.ShortComplex.UniversallyExact.Criteria
public import ReasLib.Algebra.Homology.ChainComplex.UniversallyExactResolution

/-!
# Pure projective resolutions

A pure projective resolution of a module is a universally exact augmented chain
complex whose terms are all pure projective. The constructor builds such a resolution
from an augmented complex when the augmentation stays surjective and the augmented
complex stays exact after tensoring with any module in the specified universe.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace ModuleCat

variable {A : Type u} [CommRing A]

/-- A pure projective resolution is a universally exact resolution whose module in every
degree is pure projective. -/
structure PureProjectiveResolution (M : ModuleCat.{v} A)
    extends UniversallyExactResolution M where
  /-- Every term of the resolution is pure projective. -/
  pureProjective : ∀ n, (complex.X n).PureProjective

namespace PureProjectiveResolution

variable {M : ModuleCat.{v} A}

/-- Construct a pure projective resolution from an augmented chain complex, termwise pure
projectivity, and tensor-stable surjectivity and exactness. -/
def of (complex : ChainComplex (ModuleCat.{v} A) ℕ) (π : complex.X 0 ⟶ M)
    (d_π : complex.d 1 0 ≫ π = 0)
    (pureProjective : ∀ n, (complex.X n).PureProjective)
    (augmentationSurjective : ∀ (Q : Type (max u v)) [AddCommGroup Q] [Module A Q],
      Function.Surjective (π.hom.rTensor Q))
    (augmentationExact : ∀ (Q : Type (max u v)) [AddCommGroup Q] [Module A Q],
      LinearMap.range ((complex.d 1 0).hom.rTensor Q) =
        LinearMap.ker (π.hom.rTensor Q))
    (predecessorExact : ∀ n (Q : Type (max u v)) [AddCommGroup Q] [Module A Q],
      LinearMap.range ((complex.d (n + 2) (n + 1)).hom.rTensor Q) =
        LinearMap.ker ((complex.d (n + 1) n).hom.rTensor Q)) :
    PureProjectiveResolution M :=
  { toUniversallyExactResolution :=
      UniversallyExactResolution.of complex π d_π augmentationSurjective augmentationExact
        predecessorExact
    pureProjective }

/-- Forget the termwise pure-projectivity condition on a pure projective resolution. -/
def toUniversallyExact (P : PureProjectiveResolution M) :
    UniversallyExactResolution M :=
  P.toUniversallyExactResolution

end PureProjectiveResolution

end ModuleCat
