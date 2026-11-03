/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Gysin.ClosedImmersion.Differential
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Hom
  Scheme.Hom.LocalCohomology
open AlgebraicGeometry.Scheme.DeRham.Gysin

/-Lemma 50.23.4: compatibility with the relative de Rham differentials.-/

