/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.FourierMukai.Composition

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

/- Lemma 57.8.3: under quasi-compactness and quasi-separatedness, flatness of the middle
structural morphism, and Tor-independence of the outer schemes, composition of quasicoherent
Fourier--Mukai transforms is naturally isomorphic to the transform associated to the derived
convolution kernel. -/

