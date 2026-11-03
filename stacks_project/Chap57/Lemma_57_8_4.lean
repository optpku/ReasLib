/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.FourierMukai

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.TStructure

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.FourierMukai

/- Lemma 57.8.4 (1): under Noetherian and finite-type hypotheses, a bounded coherent
kernel with proper cohomological support over `Y` and finite Tor dimension over the
inverse-image structure sheaf of `Y` sends perfect complexes on `X` to perfect complexes on `Y`.
-/

/- Lemma 57.8.4 (2): if `X ⟶ S` is of finite presentation and the kernel has a bounded
finitely presented, termwise `Y`-flat representative with proper support over `Y`, then
the Fourier--Mukai functor sends perfect complexes on `X` to perfect complexes on `Y`.
-/

/- Lemma 57.8.4 (3): if `X ⟶ S` is proper, flat, and of finite presentation and the
kernel is perfect, then the Fourier--Mukai functor sends perfect complexes on `X` to
perfect complexes on `Y`.
-/

/- Lemma 57.8.4 (4): if `S` is Noetherian, `X ⟶ S` is flat and proper, and the kernel
is perfect, then the Fourier--Mukai functor sends perfect complexes on `X` to perfect
complexes on `Y`.
-/

/- Lemma 57.8.4 (5): if `X ⟶ S` is proper, flat, and of finite presentation and the
kernel is perfect over `Y`, then the Fourier--Mukai functor sends perfect complexes on
`X` to perfect complexes on `Y`.
-/

/- Lemma 57.8.4 (6): if `S` is Noetherian, `X ⟶ S` is flat and proper, and the kernel
is perfect over `Y`, then the Fourier--Mukai functor sends perfect complexes on `X` to
perfect complexes on `Y`.
-/

end AlgebraicGeometry.Scheme.FourierMukai
