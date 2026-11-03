/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Blowup.CommonRefinement
import ReasLib.AlgebraicGeometry.Scheme.Blowup.Composition
import ReasLib.AlgebraicGeometry.Scheme.Blowup.Extension
import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Complement
import ReasLib.AlgebraicGeometry.Scheme.StrictTransform.Composition
import ReasLib.AlgebraicGeometry.Scheme.Topology.Retrocompact
import StacksCheckRecall

open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Remark 38.30.1 (1): a finite sequence of admissible blowups may be replaced by one
admissible blowup by iterating binary composition; the direct scheme and module strict
transforms are canonically isomorphic to the corresponding iterated strict transforms. -/

/- Remark 38.30.1 (2): a quasi-compact open of a quasi-compact quasi-separated scheme has
complement given by the support of finite-type ideal-sheaf data. Blowing up this ideal produces
an effective Cartier exceptional divisor whose open complement is scheme-theoretically dense. -/

#check
  (AlgebraicGeometry.Scheme.IdealSheafData.support_comap :
    ∀ {X Y : AlgebraicGeometry.Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y),
      (I.comap f).support = I.support.preimage f.continuous)

/- Remark 38.30.1 (3): a local admissible blowup over a quasi-compact open extends to the
ambient quasi-compact quasi-separated scheme. Extension followed by a finite common refinement
reduces a restriction-stable strict-transform problem that is local for finite quasi-compact
open covers to the corresponding local problems. -/

