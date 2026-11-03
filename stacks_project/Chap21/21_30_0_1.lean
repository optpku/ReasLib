/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.TopologyComparison.Sheaf
public import ReasLib.CategoryTheory.Sites.Over.Adjunction
import StacksCheckRecall

@[expose] public section

/-!
# Equation 21.30.0.1

The compatibility square of the two localized topology-comparison morphisms is owned by
`GrothendieckTopology.overMapComparison`.  The inverse-image mate and the cocontinuous
direct-image presentation are separate reusable views of the same square.
-/

open CategoryTheory

/- Equation 21.30.0.1 (0EZ2): topology comparison commutes with relocalization. -/

/- The inverse-image mate of the source square. -/

/- The canonical continuous direct-image functor on an over-site. -/

/- The cocontinuous presentation of that direct image. -/

/- The adjunction used to pass between the direct- and inverse-image views. -/

end
