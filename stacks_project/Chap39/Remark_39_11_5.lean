/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GeneralLinear.Torsor
public import ReasLib.AlgebraicGeometry.GroupScheme.Torsor.Counterexamples
public import ReasLib.AlgebraicGeometry.GroupScheme.Torsor.Field
public import ReasLib.AlgebraicGeometry.GroupScheme.Torsor.Representability

@[expose] public section

open CategoryTheory

universe u

/- Remark 39.11.5 (1): in general, a surjective pseudo-torsor under a group
scheme need not be an fpqc torsor. -/

/- Remark 39.11.5 (2): in general, an fppf torsor under the sheaf represented
by a group scheme need not have representable carrier. -/

/- Remark 39.11.5 (3): in general, an fpqc group-scheme torsor need not be
fppf-locally trivial. -/

/- Remark 39.11.5 (4): over the spectrum of a field, every surjective
pseudo-torsor is an fpqc torsor. -/

/- Remark 39.11.5 (5): an fppf sheaf torsor under an affine group scheme is
representable. -/

/- Remark 39.11.5 (6): every torsor under `GL n` over `S` is already
Zariski-locally trivial. -/

