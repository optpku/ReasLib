/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.GeneratedSubobject
import StacksCheckRecall

@[expose] public section

/- Lemma 17.4.4: an indexed family of local sections has a unique smallest containing
module-sheaf subobject. -/

/- Containment is equivalently expressed by lifting each section through the subobject
inclusion. -/

/- The canonical generated subobject realizes the least element in Lemma 17.4.4. -/

/- The least-subobject property is exposed in the rewrite-oriented form used downstream. -/

