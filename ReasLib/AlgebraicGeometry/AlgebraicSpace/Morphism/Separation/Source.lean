/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation

/-!
# Separation properties inherited from the source

A morphism of algebraic spaces whose source is separated, locally separated, or
quasi-separated over the base has the corresponding morphism property.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Separated

end Separated

namespace LocallySeparated

end LocallySeparated

namespace QuasiSeparated

end QuasiSeparated

end AlgebraicGeometry.AlgebraicSpace
