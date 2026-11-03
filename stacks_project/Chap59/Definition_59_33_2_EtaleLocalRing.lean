/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LocalRing

universe u

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.Scheme

/- The reusable declarations are owned by `ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LocalRing`.
The typed checks below preserve this source-facing module as an importable bridge. -/
#check (AlgebraicGeometry.Scheme.etaleLocalRing :
    ∀ (S : Scheme.{u}) (s : GeometricPoint S), Type u)

end AlgebraicGeometry.Scheme
