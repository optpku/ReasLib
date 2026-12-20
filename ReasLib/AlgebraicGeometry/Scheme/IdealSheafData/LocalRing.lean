/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-!
# Local rings of closed subschemes

Given ideal sheaf data defining a closed subscheme and a point of its support,
`subschemeLocalRingAt` takes the stalk of the subscheme's structure sheaf at
the point determined by that support membership.
-/

@[expose] public section

open TopCat.Presheaf

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- The local ring of a closed subscheme at a point of its support. -/
noncomputable abbrev subschemeLocalRingAt {X : Scheme.{u}} (Y : X.IdealSheafData) (p : X)
    (hp : p ∈ Y.support) : CommRingCat :=
  let Z := Y.subscheme.toLocallyRingedSpace
  stalk Z.presheaf ⟨p, hp⟩

end AlgebraicGeometry.Scheme.IdealSheafData
