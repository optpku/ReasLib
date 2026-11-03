/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.DeltaOne.Functoriality
public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.Cotensor
public import ReasLib.CategoryTheory.Functor.IndexedProduct.Op.HomFamily

/-!
# Cotensor representation of componentwise cosimplicial homotopies

This module packages a product-free `Δ[1]`-indexed homotopy as a compatible indexed-product
family and compares it with the cotensor-valued presentation whenever the displayed cotensor
exists.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject

variable {C : Type u} [Category.{v} C]
variable {U V : CosimplicialObject C} {a b : U ⟶ V}

namespace DeltaOneHomotopy

section

variable [HasCotensor (Δ[1] : SSet.{0}) V]

namespace toHomotopyHom

end toHomotopyHom

namespace equiv

end equiv

end

end DeltaOneHomotopy

end CategoryTheory.CosimplicialObject
