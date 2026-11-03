/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Support.Proper
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u

/- Lemma 30.26.9

For a locally finite type morphism of schemes, proper support of finite-type quasi-coherent
modules is preserved by biproducts, extensions, images, cokernels, and quasi-coherent quotients.
Over a locally Noetherian base, coherent modules with proper support form a Serre class.
-/

/- The one generic quotient statement applies to a quotient of either source module. -/

