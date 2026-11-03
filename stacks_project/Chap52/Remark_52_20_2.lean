/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Algebraization.NormalLocal
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open scoped ENat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

/- Remark 52.20.2 (1): completeness and Noetherianity supply a dualizing complex,
as required by assumption (2) of Lemma 52.20.1. -/

/- Remark 52.20.2 (2): the depth-dimension inequality on the punctured vanishing
locus supplies assumption (5) of Lemma 52.20.1. -/

/- Remark 52.20.2 (3): the depth-dimension inequality outside the vanishing locus
supplies assumption (6) of Lemma 52.20.1. -/

/- Remark 52.20.2 (4): finite locally free coherent formal modules on the principal
completion of the punctured spectrum admit coherent algebraizations. Locality and
the principal-ideal setup in assumptions (1) and (3) of Lemma 52.20.1 are supplied
by the existing binders; regularity follows from normal-local domain inference
and IsRegular.of_ne_zero. Compare Lemma 52.20.4 and Remark 52.20.7. -/

end AlgebraicGeometry.Scheme.CoherentFormalModules
