/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.CoherentDerived.Sibling
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.RingedSpace

universe wA vD uD u

/- Remark 57.12.3 (1): if `F`, `F' : DerivedCategory.Bounded (RingedSpace.Coh X.left.toRingedSpace) ⥤ 𝒟`
are siblings, `F` is fully faithful, and `X` is reduced and projective over `k`, then
`Nonempty (F ≅ F')`. This follows from Proposition 57.10.6 via the argument in the
proof of Theorem 57.13.3. In general it is not known whether siblings are isomorphic,
including in the Fourier–Mukai existence setting of Lemma 57.12.2. -/

/- Remark 57.12.3 (2): if `F`, `F' : DerivedCategory.Bounded (RingedSpace.Coh X.left.toRingedSpace) ⥤ 𝒟`
are siblings, `F` is fully faithful, and `X` is smooth and proper over `k`, then
`Nonempty (F ≅ F')`, as shown in Noah. -/

