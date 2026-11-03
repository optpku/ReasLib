/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SheafSystem.Pushforward

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite

noncomputable section

universe uI u

namespace AlgebraicGeometry.Scheme.Etale
namespace SheafSystem

variable {I : Type uI} [Preorder I]
variable {D : PreorderInverseSystem I Scheme.{u}}
variable {c : Cone D}

/- Lemma 59.51.9 (1): canonical compatible projection pushforwards. -/

/- Lemma 59.51.9 (2): recovery by the colimit of pulled-back projection pushforwards. -/

/- The chosen-colimit comparison remains available as a companion result. -/

end SheafSystem
end AlgebraicGeometry.Scheme.Etale
