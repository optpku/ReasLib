/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Inertia.Functoriality.Strict.LocalAction
public import ReasLib.CategoryTheory.Inertia.Functoriality.Strict.Action
public import ReasLib.CategoryTheory.Inertia.Functoriality.Comparison.Identity
public import ReasLib.CategoryTheory.Inertia.Functoriality.Comparison.Composition
public import ReasLib.CategoryTheory.Inertia.Functoriality.Computations.Action.Objects
public import ReasLib.CategoryTheory.Inertia.Functoriality.Computations.Action.TwoCell
public import ReasLib.CategoryTheory.Inertia.Functoriality.Pseudofunctor
public import ReasLib.CategoryTheory.Inertia.Functoriality.Computations.Naturality
public import ReasLib.CategoryTheory.Inertia.Functoriality.StrongTrans.Forget
public import ReasLib.CategoryTheory.Inertia.Functoriality.StrongTrans.IdentitySection

/-!
# Two-functoriality of inertia categories

Aggregate import for the inertia functoriality API. The implementation is split by
dependency layer:

* Comparison: identity and composition comparison isomorphisms;
* NatTrans: functor-category and natural-transformation action;
* Pseudofunctor: concrete strict-pseudofunctor owner;
* Strict: Cat-level strict-pseudofunctor projections;
* Computations: ordinary pseudofunctor projection formulas.

Import this module for the complete public API, or import a leaf module when only an earlier
dependency layer is needed.
-/
