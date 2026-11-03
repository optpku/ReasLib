/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.RelativeDualizing.TraceElement
import StacksCheckRecall

@[expose] public section

noncomputable section

open AlgebraicGeometry
open Algebra.FiniteType.QuasiFinite Localization.Away.Relative
open Algebra.RelativeDualizingModule
open Algebra.RelativeDualizingModule.TraceElement
open scoped Algebra.Product

universe u

/- Lemma 49.4.4: a universal trace element for a flat quasi-finite map of
Noetherian rings remains universal after Noetherian base change. -/

