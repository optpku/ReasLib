/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation.Object

/-!
# Absolute versus relative separation axioms

For an algebraic stack over a scheme `S`, being DM or quasi-DM is equivalent
to the corresponding property over `S`. Absolute separatedness and
quasi-separatedness imply the relative versions. Morphisms out of a stack
that is DM or quasi-DM over `S` inherit the same morphism axiom; the
separated and quasi-separated cases additionally require the object
diagonal of the target to be separated or quasi-separated as a
representable morphism of algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace IsDM

end IsDM

namespace IsQuasiDM

end IsQuasiDM

namespace IsSeparatedOver

end IsSeparatedOver

namespace IsQuasiSeparatedOver

end IsQuasiSeparatedOver

namespace DM

end DM

namespace QuasiDM

end QuasiDM

namespace Separated

end Separated

namespace QuasiSeparated

end QuasiSeparated

end AlgebraicGeometry.AlgebraicStack
