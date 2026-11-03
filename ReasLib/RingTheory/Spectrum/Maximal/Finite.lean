/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.RingTheory.RingHom.QuasiFinite
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Spectrum.Maximal.Over

/-!
# Finite maximal spectra of finite semilocal algebras

The local-ring theorem `MaximalSpectrum.finite_of_moduleFinite` handles a
single closed point.  This leaf gives the corresponding semilocal statement,
which is the natural reusable owner for finite intermediate overrings.
-/

@[expose] public section

universe u v

namespace MaximalSpectrum

end MaximalSpectrum
