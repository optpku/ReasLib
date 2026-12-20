/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Reduced
public import ReasLib.Topology.LocallyClosed.Subsets

/-!
# Reduced induced schemes on locally closed subsets

The open ambient subscheme, closed subset, vanishing ideal, resulting scheme,
and immersion are all explicit reusable data.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.LocallyClosedReduction

variable {X : Scheme.{u}}

/-- The open complement of the boundary of a bundled locally closed subset. -/
@[stacks 0F2L "ambient open of a locally closed reduction"]
def ambientOpen (T : LocallyCloseds X) : X.Opens :=
  ⟨coborder T, T.property.isOpen_coborder⟩

/-- The locally closed subset, viewed as a closed subset of its ambient open subscheme. -/
@[stacks 0F2L "closed subset in the ambient open"]
def closedSubset (T : LocallyCloseds X) :
    Closeds (ambientOpen T).toScheme :=
  ⟨(ambientOpen T).ι ⁻¹' T, isClosed_preimage_val_coborder⟩

/-- The reduced closed-subscheme structure on the locally closed subset inside its ambient
open. -/
@[stacks 0F2L "closed stage of a locally closed reduction"]
noncomputable abbrev closedStructure (T : LocallyCloseds X) :
    ClosedSubschemeStructure (closedSubset T) :=
  ClosedSubschemeStructure.reduced (closedSubset T)

/-- The vanishing ideal defining the reduced induced scheme on a locally closed subset. -/
@[stacks 0F2L "ideal of a locally closed reduction"]
abbrev ideal (T : LocallyCloseds X) :
    (ambientOpen T).toScheme.IdealSheafData :=
  (closedStructure T).ideal

/-- The reduced induced scheme on a locally closed subset. -/
@[stacks 0F2L "scheme on a locally closed subset"]
abbrev scheme (T : LocallyCloseds X) : Scheme.{u} :=
  (closedStructure T).subscheme

/-- The closed immersion into the ambient open subscheme. -/
@[stacks 0F2L "closed stage of a locally closed reduction"]
abbrev ιToAmbientOpen (T : LocallyCloseds X) :
    scheme T ⟶ (ambientOpen T).toScheme :=
  (closedStructure T).ι

/-- The canonical immersion of the locally closed reduced induced scheme into `X`. -/
@[stacks 0F2L "locally closed reduction immersion"]
abbrev ι (T : LocallyCloseds X) : scheme T ⟶ X :=
  ιToAmbientOpen T ≫ (ambientOpen T).ι

end AlgebraicGeometry.Scheme.LocallyClosedReduction
