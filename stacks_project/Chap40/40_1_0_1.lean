/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.TwoFibreProduct.Basic
import StacksCheckRecall

@[expose] public section

universe u v w vB

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.Groupoids.TwoFibreProduct

/- 40.1.0.1: for the quotient atlas `atlas : U ⟶ quotientStack`, write `R` for the
canonical two-fibre product `apex atlas atlas`. The square

```text
R  ───▶ U
│       │
▼       ▼
U  ───▶ quotientStack
```

with both maps `U ⟶ quotientStack` equal to `atlas` is `2`-cartesian. -/

end StackOver.Groupoids.TwoFibreProduct

end CategoryTheory
