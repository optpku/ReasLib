/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.LocalRingProperty.Basic
public import ReasLib.RingTheory.Seminormal

/-!
# Seminormal and Absolutely Weakly Normal Schemes

This leaf specializes the generic affine-local ring-property owner to the
standard seminormal and absolutely weakly normal ring conditions.
-/

@[expose] public section

open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- A scheme is seminormal when its coordinate ring is seminormal on an
affine neighbourhood of every point. -/
abbrev Seminormal (X : Scheme.{u}) : Prop :=
  X.HasRingPropertyLocally (fun A : CommRingCat.{u} ↦ SeminormalRing A)

/-- A scheme is absolutely weakly normal when its coordinate ring is
absolutely weakly normal on an affine neighbourhood of every point. -/
abbrev AbsolutelyWeaklyNormal (X : Scheme.{u}) : Prop :=
  X.HasRingPropertyLocally (fun A : CommRingCat.{u} ↦ AbsolutelyWeaklyNormalRing A)

end AlgebraicGeometry.Scheme
