/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Regular.Criteria
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 33.12.3: for a locally Noetherian scheme over a field, geometric regularity is
equivalent to regularity after every essentially finite type field extension, regularity after
every finite purely inseparable field extension, geometric regularity of every affine-open
section algebra, and that section-algebra condition on one affine open cover. -/

