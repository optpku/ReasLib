/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap10.Lemma_10_143_11.IdealAndCotangentMaps
import StacksCheckRecall

/-!
# Lemma 10.143.11

This support file records the kernel and square-zero ideal transport statements used to compare
the two extensions in the source diagram.  The ideal-to-kernel equivalence remains explicit data.

@stack 05YT
-/

@[expose] public section

-- Declarations moved out of `Lemma_10_143_11.lean` to keep the active proof file small.

open scoped TensorProduct

universe u v w x

namespace RingHom

section

variable {Aprime : Type u} {A : Type v} {Bprime : Type w} {B : Type x}
variable [CommRing Aprime] [CommRing A] [CommRing Bprime] [CommRing B]
variable (g : Aprime →+* Bprime) (qA : Aprime →+* A) (qB : Bprime →+* B) (f : A →+* B)

/-- Helper for Lemma 10.143.11: an explicit kernel equality identifies the textbook ideal model
with the actual kernel subtype. -/
noncomputable def ideal_equiv_ker
    {R : Type*} [CommRing R] {S : Type*} [CommRing S]
    (q : R →+* S) (J : Ideal R) (hJ : RingHom.ker q = J) :
    J ≃ RingHom.ker q where
  toFun x := ⟨x.1, by simpa [hJ] using x.2⟩
  invFun x := ⟨x.1, by simpa [hJ] using x.2⟩
  left_inv x := by
    rfl
  right_inv x := by
    rfl

/- Lemma 10.143.11, tag `05YT`: square-zero ideal and kernel transport support. -/

@[stacks 05YT "ideal-to-kernel equivalence"]
#check @ideal_equiv_ker

end

end RingHom
