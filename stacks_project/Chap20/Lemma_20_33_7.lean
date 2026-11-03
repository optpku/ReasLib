/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections.OverGlobal.CupProduct

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.RingedSpace.Module.Derived.Sections.OverGlobal
open AlgebraicGeometry.RingedSpace.Module.Derived.Sections.OverGlobal.MayerVietoris

/-
Lemma 20.33.7: for a cover `U ⊔ V = ⊤` of a ringed space and derived objects `K` and `M`,
the chosen tensor-compatible derived-section adjunctions on `X`, `U`, `V`, and `U ⊓ V` give a
morphism between the corresponding Mayer--Vietoris triangles.  The reusable owner packages each
adjunction and its tensor comparison as `TensorModel`; its three components are the global, open-
biproduct, and overlap cup-product maps with named object-field transports.
-/

open AlgebraicGeometry.RingedSpace.Module.Derived.Sections.OverGlobal

/- The four source choices in the textbook statement are represented by the reusable model API. -/

end
