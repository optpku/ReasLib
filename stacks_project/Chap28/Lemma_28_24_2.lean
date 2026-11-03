/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ideal.Torsion
import StacksCheckRecall

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The ideal-sheaf subobject of `𝒪_X` represented by ideal sheaf data `I`. -/
noncomputable abbrev idealSheafSubobject (I : X.IdealSheafData) :
    Subobject (SheafOfModules.unit X.ringCatSheaf : X.Modules) :=
  I.toSubobject

/- Lemma 28.24.2 (1): if `I` is a finite type quasi-coherent ideal sheaf on a scheme `X` and
`ℱ` is a quasi-coherent `𝒪_X`-module, then the subsheaf of sections annihilated by `I` is
quasi-coherent. -/

/- Lemma 28.24.2 (2): on an affine open, the image of the inclusion is the set of sections
annihilated by every section of the ideal. -/

/- Lemma 28.24.2 (3): at a point, the image of the stalk inclusion is the set of stalk sections
annihilated by every element of the stalk ideal. -/

end AlgebraicGeometry.Scheme.Modules
