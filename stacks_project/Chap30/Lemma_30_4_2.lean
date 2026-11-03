/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.AffineCover
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AffineOpenCover

/- Lemma 30.4.2: a quasi-coherent module on a quasi-compact scheme with affine diagonal has
vanishing global cohomology in degrees at least the minimal number of affine opens needed to
cover the scheme. -/

#check (number_isLeast :
  ∀ (X : Scheme.{u}) [CompactSpace X], IsLeast {t | HasCard X t} (number X))

end AlgebraicGeometry.Scheme.AffineOpenCover
