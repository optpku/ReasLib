/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.Stalk
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint
open AlgebraicGeometry.Scheme.Hom AlgebraicGeometry.Scheme.Etale

universe u

/- Lemma 63.3.11: for a separated, locally finite-type morphism, restriction
to the geometric fibre canonically identifies the lower-shriek stalk with
compactly supported global sections on that fibre. -/

