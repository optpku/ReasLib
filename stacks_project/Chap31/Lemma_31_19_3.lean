/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.Algebra.Map.Affine

open CategoryTheory TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

universe u

/- Lemma 31.19.3: a commutative square whose immersion sides are i and i' has a unique
graded conormal-algebra comparison with the canonical degreewise associated-graded formula. -/

/- The canonical comparison is available as explicit bundled graded-algebra morphism data. -/

/- On compatible affine charts, the comparison is induced by the ambient section-ring map. -/

