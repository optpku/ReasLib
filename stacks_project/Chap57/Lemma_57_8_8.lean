/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.FourierMukai.LeftAdjoint

@[expose] public section

open AlgebraicGeometry CategoryTheory
open RingedSpace.ModuleDerived.KFlat
open RingedSite.Hom.DerivedAdjunction

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.FourierMukai

/- Lemma 57.8.8: over a Noetherian scheme `S`, if `Y ⟶ S` is flat proper Gorenstein and
`X ⟶ S` is of finite type, the transform with kernel
`swap^*(K^∨ ⊗ Lpr₂^* ω^•_{Y/S})` is left adjoint to the transform with perfect kernel `K`.
Its inverse adjunction Hom equivalence gives the canonical isomorphism
`Hom_Y(N, Φ(M)) ≅ Hom_X(Φ'(N), M)`, functorial in both objects. -/

end AlgebraicGeometry.Scheme.FourierMukai
