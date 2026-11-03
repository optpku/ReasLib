/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization.AmbientSquare
import StacksCheckRecall

/-!
# Lemma 18.20.2

Both diagrams are exposed by reusable localization-square APIs.  Their underlying slice-site
comparisons remain available as fine-grained Beck--Chevalley infrastructure.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe uX vX uY vY w

namespace RingedSite.Hom

section Ambient

variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
variable [UnivLE.{max uY vX, w}] [UnivLE.{max uY vY vX, w}]

/- Lemma 18.20.2 (1) (04J1): the localized morphism from the localization at `U` to the
localization at `V`. -/

/- Lemma 18.20.2 (1) (04J1): the canonical forward `2`-morphism between the two paths from
the localization at `U` to the ambient ringed topos of `Y`. -/

/- Lemma 18.20.2 (1) (04J1): the comparison in the ambient localization square is
invertible on its underlying direct-image natural transformation. -/

/- Lemma 18.20.2 (1) (04J1): the reusable square contains all four morphisms of ringed
topoi and their forward `2`-cell. -/

/- Lemma 18.20.2 (1) (04J1): the ambient square is invertible. -/

end Ambient

section Functoriality

variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
variable [UnivLE.{max uY vY vX, w}]

/- Lemma 18.20.2 (2) (04J1): the canonical forward `2`-morphism between the two composites
of localized morphisms and relocalizations. -/

/- Lemma 18.20.2 (2) (04J1): the reusable square contains all four morphisms of ringed
topoi and their forward `2`-cell. -/

/- Lemma 18.20.2 (2) (04J1): the relocalization square is invertible. -/

/- The functor-level inverse-image square is the fine-grained site-theoretic core of the
ringed-topos comparison above. -/

end Functoriality

end RingedSite.Hom
