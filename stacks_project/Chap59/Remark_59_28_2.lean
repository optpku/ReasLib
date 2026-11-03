/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Kummer
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.AssociatedModule

noncomputable section

universe u

/- Remark 59.28.2: The Kummer short-exactness assertion fails on the big
Zariski topology, while exactness also holds on the big smooth site. -/

/- Remark 59.28.2 (1): Replacing étale by Zariski can destroy short
exactness for the Kummer sequence. -/

/- Remark 59.28.2 (2): The Kummer sequence is short exact on the big smooth
site. -/

end
