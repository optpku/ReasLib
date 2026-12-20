/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.AlgebraicTopology.DoldKan.PInfty
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The image of the complementary Dold--Kan projector

This file owns the canonical chain-level and degreewise images of `QInfty`. It does not depend on
the degreewise span presentation of degenerate simplices, so downstream developments can use the
projector image without importing that source-facing model.

@stack 019A
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Subobject
open AlgebraicTopology
open scoped Simplicial DoldKan

noncomputable section

universe v u

namespace AlgebraicTopology.DoldKan.QInfty

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The complementary Dold--Kan projector as a natural endomorphism of the alternating-face
complex functor. -/
@[stacks 019A "degenerate projector natural transformation"]
noncomputable def natTrans (C : Type u) [Category.{v} C] [Preadditive C] :
    alternatingFaceMapComplex C ⟶ alternatingFaceMapComplex C :=
  𝟙 _ - natTransPInfty C

section Image

variable [HasImages (ChainComplex C ℕ)]

/-- The image complex of `QInfty` at a simplicial object. -/
@[stacks 019A "canonical degenerate projector image complex"]
noncomputable def image (U : SimplicialObject C) : ChainComplex C ℕ :=
  Limits.image (QInfty : K[U] ⟶ K[U])

/-- The canonical projection from an alternating-face complex to the image of `QInfty`. -/
@[stacks 019A "canonical degenerate projector image projection"]
noncomputable def toImage (U : SimplicialObject C) : K[U] ⟶ QInfty.image U :=
  Limits.factorThruImage (QInfty : K[U] ⟶ K[U])

/-- The canonical inclusion of the image of `QInfty` into an alternating-face complex. -/
@[stacks 019A "canonical degenerate projector image inclusion"]
noncomputable def fromImage (U : SimplicialObject C) : QInfty.image U ⟶ K[U] :=
  Limits.image.ι (QInfty : K[U] ⟶ K[U])

end Image

section ImageFunctor

variable [HasImages (ChainComplex C ℕ)] [HasImageMaps (ChainComplex C ℕ)]

namespace toImage

end toImage

namespace fromImage

end fromImage

end ImageFunctor

section Split

variable [hI : HasImages (ChainComplex C ℕ)] [hE : HasStrongEpiImages (ChainComplex C ℕ)]

include hE

namespace fromImage

end fromImage

namespace toImage

end toImage

end Split

section DegreeImage

variable [HasImages C]

/-- The degree-`n` image subobject of the complementary Dold--Kan projector. -/
@[stacks 019A "degenerate projector degree image subobject"]
noncomputable def degreeSubobject (U : SimplicialObject C) (n : ℕ) :
    Subobject (U _⦋n⦌) :=
  Limits.imageSubobject ((QInfty : K[U] ⟶ K[U]).f n)

/-- The canonical projection to the degree-`n` image subobject of `QInfty`. -/
@[stacks 019A "degenerate projector degree image projection"]
noncomputable def degreeProjection (U : SimplicialObject C) (n : ℕ) :
    U _⦋n⦌ ⟶ (QInfty.degreeSubobject U n : C) :=
  Limits.factorThruImageSubobject ((QInfty : K[U] ⟶ K[U]).f n)

end DegreeImage

end AlgebraicTopology.DoldKan.QInfty
