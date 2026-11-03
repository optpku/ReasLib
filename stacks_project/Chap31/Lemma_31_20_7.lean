/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject.Regularity.Affine
public import Mathlib.AlgebraicGeometry.Noetherian
import StacksCheckRecall

@[expose] public section

open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry

/-- The ideal of structure-sheaf sections represented by an ideal subobject over an open. -/
noncomputable abbrev idealSheafSectionIdeal {X : Scheme.{u}}
    (I : Scheme.IdealSubobject X) (U : X.Opens) :=
  SheafOfModules.RingedSite.IdealSheaf.sections I (op U)

end AlgebraicGeometry

/- Lemma 31.20.7 (1): an ideal sheaf is regular if and only if every point of its quotient
support has an affine neighborhood on which ideal sections generate the sheaf and their images
generate the section ideal as a regular sequence. -/

/- Lemma 31.20.7 (2): an ideal sheaf is Koszul-regular if and only if every point of its quotient
support has an affine neighborhood on which ideal sections generate the sheaf and their images
generate the section ideal as a Koszul-regular sequence. -/

/- Lemma 31.20.7 (3): an ideal sheaf is `H₁`-regular if and only if every point of its quotient
support has an affine neighborhood on which ideal sections generate the sheaf and their images
generate the section ideal as an `H₁`-regular sequence. -/

/- Lemma 31.20.7 (4): an ideal sheaf is quasi-regular if and only if every point of its quotient
support has an affine neighborhood on which ideal sections generate the sheaf and their images
generate the section ideal as a quasi-regular sequence. -/

