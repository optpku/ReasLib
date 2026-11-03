/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.TwoFibreProduct.Thin
import StacksCheckRecall

@[expose] public section

namespace CategoryTheory

/- Lemma 8.6.7: if one leg into a stack in groupoids is faithful and the other source is a
stack in setoids, their canonical two-fibre product is a stack in setoids.  The general owner
only assumes setoid fibers on the second source. -/

/- The symmetric right-leg form avoids forcing consumers to swap the cospan manually. -/

/- The reusable proof is split into the fiberwise thinness statement and the resulting
fibered-in-setoids statement. -/

end CategoryTheory
