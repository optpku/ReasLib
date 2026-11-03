/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Existence
import StacksCheckRecall

@[expose] public section

namespace CategoryTheory

/- Lemma 8.8.1 (02ZN): a stackification comparison has Hom-presheaf sheafification maps and is
locally essentially surjective on objects. A target stack with these two properties exists and is
unique up to a uniquely compatible equivalence. -/

#check @Presheaf.IsSheafification

/- The uniqueness witness is also available as explicit comparison data.  These checks expose the
  Type-valued owner without replacing the proposition-level source statement. -/

end CategoryTheory
