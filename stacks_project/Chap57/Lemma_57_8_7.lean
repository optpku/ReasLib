/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.FourierMukai.RightAdjoint

@[expose] public section

open AlgebraicGeometry CategoryTheory
open RingedSpace.ModuleDerived.KFlat
open RingedSite.Hom.DerivedAdjunction

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.FourierMukai

/- Lemma 57.8.7 (1): for a pseudo-coherent Fourier--Mukai kernel and a chosen right adjoint to
the second projection pushforward, the canonical Hom comparison is bijective when the target
object is perfect. -/

/- Lemma 57.8.7 (2): if the kernel is perfect and `X ⟶ S` is proper, flat, and of finite
presentation, the canonical Hom comparison is bijective for every target object. -/

end AlgebraicGeometry.Scheme.FourierMukai
