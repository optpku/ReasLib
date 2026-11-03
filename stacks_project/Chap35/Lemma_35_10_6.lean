/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.BigQuasicoherent.Colimits
import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.InternalHom.FiniteLocallyFree
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme.AssociatedModule

variable (S : Scheme.{u}) (J : Type v) [Category.{w} J]

/- Lemma 35.10.6 (1): quasi-coherent modules on the big fppf site have
universe-compatible colimits. -/

variable (σ : SmallStandardTopology)

/- Lemma 35.10.6 (2): these colimits agree with ambient colimits on the big
Zariski and big étale sites. -/

/- Lemma 35.10.6 (3): these colimits agree with ambient colimits on the big
fppf site. -/

variable (F G : Scheme.QCoh S)

/- Lemma 35.10.6 (4): the common quasi-coherent value of the tensor product. -/

/- Lemma 35.10.6 (5): the big Zariski and big étale tensor comparisons are
invertible. -/

/- Lemma 35.10.6 (6): the big fppf tensor comparison is invertible. -/

/- Lemma 35.10.6 (7): finite local freeness agrees between the scheme and its
big Zariski or big étale associated module. -/

/- Lemma 35.10.6 (8): finite local freeness agrees between the scheme and its
big fppf associated module. -/

variable [F.obj.IsFiniteLocallyFree]

/- Lemma 35.10.6 (9): the common quasi-coherent value of internal Hom from a
finite locally free source. -/

/- Lemma 35.10.6 (10): the big Zariski and big étale internal-Hom comparisons
from a finite locally free source are invertible. -/

/- Lemma 35.10.6 (11): the big fppf internal-Hom comparison from a finite
locally free source is invertible. -/

end AlgebraicGeometry.Scheme.AssociatedModule
