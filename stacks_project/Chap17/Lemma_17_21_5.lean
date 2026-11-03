/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.TensorPower.Properties
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.Properties
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricPower.Properties
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorPower
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.ExteriorPower
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.SymmetricPower
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open SheafOfModules
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

universe u

/- Lemma 17.21.5 (1) (01CK), tensor power: tensor powers preserve local generation by sections. -/

/- Lemma 17.21.5 (1) (01CK), exterior power: exterior powers preserve local generation by sections. -/

/- Lemma 17.21.5 (1) (01CK), symmetric power: symmetric powers preserve local generation by sections. -/

/- Lemma 17.21.5 (2) (01CK), tensor power: tensor powers preserve finite type. -/

/- Lemma 17.21.5 (2) (01CK), exterior power: exterior powers preserve finite type. -/

/- Lemma 17.21.5 (2) (01CK), symmetric power: symmetric powers preserve finite type. -/

/- Lemma 17.21.5 (3) (01CK), tensor power: tensor powers preserve finite presentation. -/

/- Lemma 17.21.5 (3) (01CK), exterior power: exterior powers preserve finite presentation. -/

/- Lemma 17.21.5 (3) (01CK), symmetric power: symmetric powers preserve finite presentation. -/

/- Lemma 17.21.5 (4) (01CK), tensor power: positive tensor powers of a coherent module sheaf are coherent. -/

/- Lemma 17.21.5 (4) (01CK), exterior power: positive exterior powers of a coherent module sheaf are coherent. -/

/- Lemma 17.21.5 (4) (01CK), symmetric power: positive symmetric powers of a coherent module sheaf are coherent. -/

/- Lemma 17.21.5 (5) (01CK), tensor power: tensor powers preserve quasi-coherence. -/

/- Lemma 17.21.5 (5) (01CK), exterior power: exterior powers preserve quasi-coherence. -/

/- Lemma 17.21.5 (5) (01CK), symmetric power: symmetric powers preserve quasi-coherence. -/

/- Lemma 17.21.5 (6) (01CK), tensor power: tensor powers preserve local freeness. -/

/- Lemma 17.21.5 (6) (01CK), exterior power: exterior powers preserve local freeness. -/

/- Lemma 17.21.5 (6) (01CK), symmetric power: symmetric powers preserve local freeness. -/

/- The generic fixed-rank refinement records the binomial rank of exterior powers. -/

/- Finite local freeness is registered as a single reusable property, so downstream arguments do
not need to rebuild the local-free and finite-type witnesses separately. -/

/- The corresponding generic refinement for tensor powers records the multiplicative rank
formula `(rank F) ^ n`; this is the reusable API for later determinant and graded constructions. -/

