/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.Representability
import StacksCheckRecall

open CategoryTheory
open AlgebraicGeometry

@[expose] public section

universe u

/- Remark 59.56.4: every sheaf on the chosen small étale site of a field spectrum
is represented by an ambient étale scheme. The representing scheme need not be
an object of the chosen small site, so this is not necessarily representability
in the sense of Sites, Definition 7.12.3. -/

/- The chosen small site does not represent all of its set-valued sheaves by
its own objects: the size obstruction is unconditional. -/

