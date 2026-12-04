/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.InfinitesimalDeformation.Products
public import ReasLib.AlgebraicGeometry.GroupoidsOver.ObstructionTheory.Products
public import ReasLib.AlgebraicGeometry.GroupoidsOver.OpennessOfVersality
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LimitPreserving
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable
public import ReasLib.CategoryTheory.Fibered.Groupoids.Diagonal.Construction

/-!
# Obstruction theory and openness of versality

This module gathers the product imports for infinitesimal deformations and obstruction
theories of categories fibred in groupoids, together with the openness of versality axiom.
It also re-exports limit preservation, representability by algebraic spaces, and the
construction of the diagonal into the self 2-fibre product.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.GroupoidsOver

end AlgebraicGeometry.GroupoidsOver
