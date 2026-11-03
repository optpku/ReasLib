/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.MayerVietoris
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry TopologicalSpace
open RingedSite RingedSite.Hom
open AlgebraicGeometry.Scheme.Crystalline

noncomputable section

universe u

/- Remark 60.24.2 (Mayer-Vietoris)
For a compatible morphism of prime-local divided-power bases and source schemes,
a cover of the source by two opens gives a distinguished triangle of crystalline
derived direct images. The coefficients on each open and their intersection are
the restrictions of the original module sheaf. The three vertices are the global
direct image, the biproduct of the two open direct images, and the intersection
direct image; the last arrow maps to the positive-one shift of the first vertex.
-/

