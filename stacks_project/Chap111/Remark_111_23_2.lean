/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Finite.BasicOpen
public import ReasLib.Algebra.Module.Flat.BasicOpen
public import ReasLib.Algebra.Module.FinitePresentation.BasicOpen
import StacksCheckRecall

@[expose] public section

universe u v w

open PrimeSpectrum
open scoped PrimeSpectrum

/- Remark 111.23.2 (1): finite generation of an A-module is Zariski-local on a
principal-open cover Spec(A) = ⋃ D(f_i), equivalently Ideal.span = ⊤. -/

/- Remark 111.23.2 (2): flatness of an A-module is Zariski-local on a
principal-open cover Spec(A) = ⋃ D(f_i), equivalently Ideal.span = ⊤. -/

/- Remark 111.23.2 (3): finite presentation of an A-module is Zariski-local on a
principal-open cover Spec(A) = ⋃ D(f_i), equivalently Ideal.span = ⊤. -/

