/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk.InternalHom
import StacksCheckRecall

/-!
# Internal Hom and stalks

The reusable comparison and both finiteness clauses live in ReasLib.  This file records the
source correspondence only.
-/

@[expose] public section

open AlgebraicGeometry

/- Lemma 17.22.4 (01CP), canonical map: the stalk of the sheaf internal Hom maps to the internal
Hom of the stalk modules. -/

/- The finite-presentation comparison is available as explicit Iso data. -/

/- Lemma 17.22.4 (01CP), first clause: finite type of the source makes the comparison
injective. -/

/- The same finite-type conclusion is registered for categorical downstream use. -/

/- Lemma 17.22.4 (01CP), second clause: finite presentation of the source makes the comparison
an isomorphism. -/

/- The explicit comparison is characterized by its uncurried evaluation map. -/

/- The comparison is natural in the target and contravariantly natural in the source. -/

/- Fixed-source comparisons assemble into a reusable natural transformation and natural Iso. -/

