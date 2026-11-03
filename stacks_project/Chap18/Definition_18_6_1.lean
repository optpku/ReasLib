/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Basic
import StacksCheckRecall

@[expose] public section

/-!
# Definition 18.6.1

The ringed-site object and its explicit identity and composition operations are supplied by the reusable owner
`RingedSite` in `ReasLib.AlgebraicGeometry.RingedSite.Basic`.
-/

open CategoryTheory

universe u v w uX vX uY vY uZ vZ

/- Definition 18.6.1 (1): a site equipped with a sheaf of rings determines a ringed site. -/

/- Definition 18.6.1 (2): morphisms of ringed sites are the bundled site morphisms with their
adjoint structure-sheaf maps. -/

/- Definition 18.6.1 (3): morphisms compose across independent site universes through the
explicit composition operation on ringed-site morphisms. -/

