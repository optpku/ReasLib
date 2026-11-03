/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Cech.ComparisonData
import StacksCheckRecall

/-!
# Lemma 25.6.4 compatibility

The coefficient-natural comparison, additive-presheaf second page, functoriality in both
variables, and filtered abutment are owned by the presheaf-target Cech comparison leaf.
-/

/- Lemma 25.6.4 [stacks 09VX], primary comparison clause: the Cech complex maps naturally in
the coefficient sheaf to derived cohomology over the target presheaf in `D⁺`. -/

/- Lemma 25.6.4 [stacks 09VX], degreewise consequence of the derived comparison. -/

/- The comparisons used by the spectral system are simultaneously natural in refinement
classes and coefficient sheaves. -/

/- Lemma 25.6.4 [stacks 09VX], spectral-sequence clause: the construction is functorial in the
coefficient sheaf and the hypercovering, with the canonical Cech second page and a filtered
abutment to cohomology over the target presheaf. -/

#check @CategoryTheory.Sheaf.cohomologyOverPresheafFunctor

