/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Finite.BasicOpen
public import ReasLib.Algebra.Module.Flat.BasicOpen
import StacksCheckRecall

@[expose] public section

universe u v w

open PrimeSpectrum
open scoped PrimeSpectrum

/- Exercise 111.23.1 (1): if `Spec(A) = ⋃ D(f i)`, equivalently `(⨆ i, D(f i)) = ⊤`, and each
`LocalizedModule.Away (f i) M` is a finite module over `Localization.Away (f i)`, then `M` is a
finite `A`-module. -/

/- Exercise 111.23.1 (2): if `Spec(A) = ⋃ D(f i)`, equivalently `(⨆ i, D(f i)) = ⊤`, and each
`LocalizedModule.Away (f i) M` is a flat module over `Localization.Away (f i)`, then `M` is a
flat `A`-module. -/

