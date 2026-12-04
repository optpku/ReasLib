/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Etale

/-!
# Étale components of descent data

This module re-exports the interface for descent data whose scheme over
the covering base is étale. For an étale scheme over the original base,
the component of the canonical descent datum is its base change and is
therefore étale.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.DescentData.Etale

variable {S' S : Scheme.{u}}

end Etale
end DescentData
end Scheme
end AlgebraicGeometry

end
