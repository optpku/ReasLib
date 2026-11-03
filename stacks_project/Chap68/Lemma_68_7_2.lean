/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.Specialization

/-!
# No specializations in étale fibres over a locally Noetherian algebraic space

An étale morphism from a scheme to a locally Noetherian algebraic space has no
nontrivial specializations among scheme points that map to the same point of the
algebraic space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 68.7.2: Let `S` be a scheme, `X` a locally Noetherian algebraic space over `S`,
and `φ : ofOver U ⟶ X` an étale morphism from a scheme. If `u` and `u'` map to the
same point of `X` and `u'` specializes to `u`, then `u = u'`. -/

end AlgebraicGeometry.AlgebraicSpace
