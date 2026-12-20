/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Additive
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed.ModuleCat
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Functor
public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise.FiniteProjective
public import ReasLib.CategoryTheory.Monoidal.Closed.LaxMonoidal
public import ReasLib.CategoryTheory.Iso.Explicit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Scalar extension of module-valued Hom complexes

This leaf owns the canonical comparison obtained from the lax-monoidal structure on extension of
scalars.  The raw map is available without finiteness hypotheses; boundedness and finite
projectivity are hypotheses only on the `IsIso` upgrade.  Keeping those two layers separate lets
downstream arguments use the comparison map even when it is not invertible.

The closed module-complex instance used by this leaf is currently universe-aligned in Mathlib, so
the two module rings share `u`; the module-level flatness and arbitrary-ring-map relative leaves
below this layer remain universe-polymorphic.
@stack 0E1U
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace CochainComplex.HomComplex

variable {A B : Type u} [CommRing A] [CommRing B]

namespace ScalarExtension

/-- Degreewise extension of scalars on integer cochain complexes. -/
@[stacks 0E1U "degreewise scalar extension of cochain complexes"]
abbrev functor (σ : A →+* B) :
    CochainComplex (ModuleCat A) ℤ ⥤ CochainComplex (ModuleCat B) ℤ :=
  Functor.Cochain.map (ModuleCat.extendScalars σ)

/- Proof strategy: reduce to the finite support window, apply the tensor-Hom comparison for
finite-projective source components, and assemble the degreewise isomorphisms. -/

/- Proof strategy: transport `internalHomComparison_isIso` across the two explicit
`moduleComplexIso` maps in `comparison`. -/

/- The finite-window specialization is the usual downstream entry point: it returns concrete
comparison data without asking callers to install the proposition-level `IsIso` result. -/

/- Proof strategy: apply the shape-independent `CochainComplex.plus_map` theorem to the
extension-of-scalars functor and the supplied lower support witness. -/

end ScalarExtension

end CochainComplex.HomComplex
