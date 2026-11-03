/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ValuativeCriterion.CompleteDVR.Separated
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ValuativeCriterion.CompleteDVR.Proper

/-!
# Remark 69.19.3

The Noetherian valuative criteria for morphisms of algebraic spaces suffice when
tested on complete discrete valuation rings. More generally, any extension-dense
class of discrete valuation rings suffices, including complete DVRs with
algebraically closed residue field.

In the existence hypotheses, `ValuativeCommSq.Extension` already stores a lift
of the extended square, a dominating ring extension, compatible fraction-field
algebras, and scalar towers. Thus the complete-DVR existence condition requires
an actual unique lift after an extension of complete DVRs.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Remark 69.19.3 (Variant for complete discrete valuation rings)
(1) Uniqueness on complete DVR squares implies separatedness under the
Noetherian finiteness hypotheses. -/

/- (2) A unique lift after a complete-DVR extension implies properness under
the Noetherian finiteness hypotheses; separatedness is a consequence. -/

/- (3) Uniqueness can be tested on any extension-dense class of DVRs. -/

/- (4) For a separated morphism, existence follows from lifts after extensions
within an extension-dense class. The extension itself supplies the lift. -/

/- (5) Complete DVRs with algebraically closed residue field are extension-dense. -/

