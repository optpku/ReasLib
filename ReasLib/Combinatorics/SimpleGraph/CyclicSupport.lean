/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Cyclic supports in simple graphs

A cyclic support is an injectively labeled list of vertices indexed by a
finite cyclic order. Forward offsets modulo the length describe the required
adjacencies for cycles, antiholes, and webs.

Cycle edges join consecutive labels. Antihole edges join distinct,
nonconsecutive labels. The chordless cycle and induced antihole predicates
require exactly the corresponding edges on the support. A web of width `k`
requires edges between distinct labels at cyclic distance at most `k`.
-/

@[expose] public section

variable {V : Type}

/-- The cyclic forward offset from `i` to `j` on `Fin m`, computed modulo `m`. -/
def Fin.cyclicOffset {m : ℕ} (i j : Fin m) : ℕ :=
  (j.1 + m - i.1) % m

/-- `Fin.cyclicOffset i j` is definitionally the forward modular difference from `i` to `j`. -/
theorem Fin.cyclicOffset_eq {m : ℕ} (i j : Fin m) :
    Fin.cyclicOffset i j = (j.1 + m - i.1) % m := rfl

/-- A finite cyclic support in the ambient vertex type `V` is an injectively labelled cyclic
vertex set. -/
structure CyclicSupport (V : Type) where
  /-- The number of labelled vertices. -/
  length : ℕ
  /-- The injective cyclic labelling of those vertices. -/
  verts : Fin length ↪ V

/-- A cyclic support can be used as its vertex-labelling map. -/
@[implicit_reducible] def CyclicSupport.coeFun : CoeFun (CyclicSupport V) (fun C ↦ Fin C.length → V) where
  coe C := C.verts

/-- The finite vertex set underlying a cyclic support. -/
def CyclicSupport.vertexFinset (C : CyclicSupport V) : Finset V :=
  Finset.univ.map C.verts

/-- A vertex lies in `C.vertexFinset` exactly when it appears in the cyclic labelling of `C`. -/
theorem CyclicSupport.mem_vertexFinset_iff
    (C : CyclicSupport V) {v : V} :
    v ∈ C.vertexFinset ↔ ∃ i : Fin C.length, C.verts i = v := by
  simp [CyclicSupport.vertexFinset]

/-- A finite cyclic support in the ambient vertex type `V`, represented by an injective cyclic
labelling. -/
structure CycleSupport (V : Type) extends CyclicSupport V where
  /-- A cycle support has at least three vertices. -/
  length_ge_three : 3 ≤ length

/-- A cycle support can be used as its vertex-labelling map. -/
@[implicit_reducible] def CycleSupport.coeFun : CoeFun (CycleSupport V) (fun C ↦ Fin C.length → V) where
  coe C := C.verts

/-- The finite vertex set underlying a cyclic support. -/
abbrev CycleSupport.vertexFinset (C : CycleSupport V) : Finset V :=
  C.toCyclicSupport.vertexFinset

/-- A vertex lies in `C.vertexFinset` exactly when it appears in the cyclic labelling of `C`. -/
theorem CycleSupport.mem_vertexFinset_iff
    (C : CycleSupport V) {v : V} :
    v ∈ C.vertexFinset ↔ ∃ i : Fin C.length, C.verts i = v := by
  simpa [CycleSupport.vertexFinset] using
    (C.toCyclicSupport.mem_vertexFinset_iff :
      v ∈ C.toCyclicSupport.vertexFinset ↔ ∃ i : Fin C.length, C.verts i = v)

/-- The support `C` is contained in `G` as a cycle when consecutive labelled vertices are
adjacent in `G`. -/
def CycleSupport.IsContainedIn (C : CycleSupport V) (G : SimpleGraph V) : Prop :=
  ∀ i : Fin C.length,
    G.Adj (C.verts i)
      (C.verts
        ⟨(i.1 + 1) % C.length,
          Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) C.length_ge_three)⟩)

/-- `C.IsContainedIn G` means exactly that every consecutive pair in the cyclic order is an edge
of `G`. -/
theorem CycleSupport.isContainedIn_iff
    (C : CycleSupport V) (G : SimpleGraph V) :
    C.IsContainedIn G ↔
      ∀ i : Fin C.length,
        G.Adj (C.verts i)
          (C.verts
            ⟨(i.1 + 1) % C.length,
              Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) C.length_ge_three)⟩) := Iff.rfl

/-- The support `C` is chordless in `G` when the only edges of `G` between cycle vertices are the
cycle edges themselves. -/
def CycleSupport.IsChordlessIn (C : CycleSupport V) (G : SimpleGraph V) : Prop :=
  C.IsContainedIn G ∧
    ∀ i j : Fin C.length, G.Adj (C.verts i) (C.verts j) →
      Fin.cyclicOffset i j = 1 ∨ Fin.cyclicOffset j i = 1

/-- `C.IsChordlessIn G` unfolds to containing the cycle edges and forbidding extra chords among
the labelled cycle vertices. -/
theorem CycleSupport.isChordlessIn_iff
    (C : CycleSupport V) (G : SimpleGraph V) :
    C.IsChordlessIn G ↔
      C.IsContainedIn G ∧
        ∀ i j : Fin C.length, G.Adj (C.verts i) (C.verts j) →
          Fin.cyclicOffset i j = 1 ∨ Fin.cyclicOffset j i = 1 := Iff.rfl

/-- An antihole support in the ambient vertex type `V`, represented by an injective cyclic
labelling. -/
structure AntiholeSupport (V : Type) extends CyclicSupport V where
  /-- An antihole has at least five vertices. -/
  length_ge_five : 5 ≤ length

/-- An antihole support can be used as its vertex-labelling map. -/
@[implicit_reducible] def AntiholeSupport.coeFun : CoeFun (AntiholeSupport V) (fun H ↦ Fin H.length → V) where
  coe H := H.verts

/-- The finite vertex set underlying an antihole support. -/
abbrev AntiholeSupport.vertexFinset (H : AntiholeSupport V) : Finset V :=
  H.toCyclicSupport.vertexFinset

/-- A vertex lies in `H.vertexFinset` exactly when it appears in the antihole labelling. -/
theorem AntiholeSupport.mem_vertexFinset_iff
    (H : AntiholeSupport V) {v : V} :
    v ∈ H.vertexFinset ↔ ∃ i : Fin H.length, H.verts i = v := by
  simpa [AntiholeSupport.vertexFinset] using
    (H.toCyclicSupport.mem_vertexFinset_iff :
      v ∈ H.toCyclicSupport.vertexFinset ↔ ∃ i : Fin H.length, H.verts i = v)

/-- The support `H` is contained in `G` as an antihole when every nonconsecutive labelled pair is
an edge of `G`. -/
def AntiholeSupport.IsContainedIn (H : AntiholeSupport V) (G : SimpleGraph V) : Prop :=
  ∀ i j : Fin H.length,
    i ≠ j →
      2 ≤ Fin.cyclicOffset i j →
      2 ≤ Fin.cyclicOffset j i →
      G.Adj (H.verts i) (H.verts j)

/-- `H.IsContainedIn G` means that each pair prescribed by the antihole pattern is an edge of
`G`. -/
theorem AntiholeSupport.isContainedIn_iff
    (H : AntiholeSupport V) (G : SimpleGraph V) :
    H.IsContainedIn G ↔
      ∀ i j : Fin H.length,
        i ≠ j →
          2 ≤ Fin.cyclicOffset i j →
          2 ≤ Fin.cyclicOffset j i →
          G.Adj (H.verts i) (H.verts j) := Iff.rfl

/-- The support `H` is induced in `G` as an antihole when the edges of `G` on its labelled
vertices are exactly the antihole edges. -/
def AntiholeSupport.IsInducedIn (H : AntiholeSupport V) (G : SimpleGraph V) : Prop :=
  ∀ i j : Fin H.length,
    G.Adj (H.verts i) (H.verts j) ↔
      i ≠ j ∧ 2 ≤ Fin.cyclicOffset i j ∧ 2 ≤ Fin.cyclicOffset j i

/-- `H.IsInducedIn G` unfolds to equality between the induced graph on `H.vertexFinset` and the
antihole edge pattern. -/
theorem AntiholeSupport.isInducedIn_iff
    (H : AntiholeSupport V) (G : SimpleGraph V) :
    H.IsInducedIn G ↔
      ∀ i j : Fin H.length,
        G.Adj (H.verts i) (H.verts j) ↔
          i ≠ j ∧ 2 ≤ Fin.cyclicOffset i j ∧ 2 ≤ Fin.cyclicOffset j i := Iff.rfl

/-- An induced antihole support is automatically contained as an antihole support. -/
theorem AntiholeSupport.IsInducedIn.isContainedIn
    {H : AntiholeSupport V} {G : SimpleGraph V}
    (hInd : H.IsInducedIn G) :
    H.IsContainedIn G := by
  intro i j hij hij₁ hij₂
  exact (hInd i j).2 ⟨hij, hij₁, hij₂⟩

/-- A web support `W_n^k` in the ambient vertex type `V`, represented by an injective cyclic
labelling of the `n` vertices together with the web width `k`. -/
structure WebSupport (V : Type) extends CyclicSupport V where
  /-- The web parameter `k`. -/
  width : ℕ
  /-- The web parameter is positive. -/
  width_pos : 0 < width
  /-- The web condition `2k + 1 ≤ n`. -/
  width_bound : 2 * width + 1 ≤ length

/-- A web support can be used as its vertex-labelling map. -/
@[implicit_reducible] def WebSupport.coeFun : CoeFun (WebSupport V) (fun W ↦ Fin W.length → V) where
  coe W := W.verts

/-- The finite vertex set underlying a web support. -/
abbrev WebSupport.vertexFinset (W : WebSupport V) : Finset V :=
  W.toCyclicSupport.vertexFinset

/-- A vertex lies in `W.vertexFinset` exactly when it appears in the web labelling. -/
theorem WebSupport.mem_vertexFinset_iff
    (W : WebSupport V) {v : V} :
    v ∈ W.vertexFinset ↔ ∃ i : Fin W.length, W.verts i = v := by
  simpa [WebSupport.vertexFinset] using
    (W.toCyclicSupport.mem_vertexFinset_iff :
      v ∈ W.toCyclicSupport.vertexFinset ↔ ∃ i : Fin W.length, W.verts i = v)

/-- The support `W` is contained in `G` as a web when every pair whose cyclic distance is at most
`k = W.width` is adjacent in `G`. -/
def WebSupport.IsContainedIn (W : WebSupport V) (G : SimpleGraph V) : Prop :=
  ∀ i j : Fin W.length,
    i ≠ j →
      (Fin.cyclicOffset i j ≤ W.width ∨ Fin.cyclicOffset j i ≤ W.width) →
      G.Adj (W.verts i) (W.verts j)

/-- `W.IsContainedIn G` means that the edge pattern prescribed by the web parameters occurs in
`G`. -/
theorem WebSupport.isContainedIn_iff
    (W : WebSupport V) (G : SimpleGraph V) :
    W.IsContainedIn G ↔
      ∀ i j : Fin W.length,
        i ≠ j →
          (Fin.cyclicOffset i j ≤ W.width ∨ Fin.cyclicOffset j i ≤ W.width) →
          G.Adj (W.verts i) (W.verts j) := Iff.rfl

/-- The cyclic offset from `i` to `j` is the value of the modular
`Fin` difference `j - i`. -/
lemma Fin.cyclicOffset_eq_sub_val {m : ℕ} [NeZero m] (i j : Fin m) :
    Fin.cyclicOffset i j = (j - i).1 := by
  -- Split on the linear order of `i` and `j`, then reduce to the two standard modular forms.
  rw [Fin.cyclicOffset_eq]
  by_cases hij : i ≤ j
  · rw [show j.1 + m - i.1 = (j.1 - i.1) + m by omega, Nat.add_mod_right,
      Fin.sub_val_of_le hij]
    exact Nat.mod_eq_of_lt (by omega)
  · have hij' : j < i := lt_of_not_ge hij
    have hsub : (j - i).1 = m + j.1 - i.1 := by
      exact (Fin.coe_sub_iff_lt (a := j) (b := i)).2 hij'
    have hmod_lt : j.1 + m - i.1 < m := by
      omega
    rw [Nat.mod_eq_of_lt hmod_lt]
    calc
      j.1 + m - i.1 = m + j.1 - i.1 := by omega
      _ = (j - i).1 := hsub.symm

/- Cyclic offset characterizations from the stable-set bounds by Ziyu Wang and Zaiwen Wen. -/
/-- The forward cyclic offset vanishes exactly when its endpoints coincide. -/
lemma Fin.cyclicOffset_eq_zero_iff {m : ℕ} [NeZero m] (i j : Fin m) :
    Fin.cyclicOffset i j = 0 ↔ i = j := by
  -- In the additive group `Fin m`, subtraction vanishes exactly on the diagonal.
  rw [Fin.cyclicOffset_eq_sub_val]
  constructor
  · intro h
    have hsub : j - i = 0 := Fin.ext h
    exact (sub_eq_zero.mp hsub).symm
  · rintro rfl
    simp

/-- On a cycle of length at least two, forward offset one identifies the successor. -/
lemma Fin.cyclicOffset_eq_one_iff {m : ℕ} [NeZero m]
    (hm : 2 ≤ m) (i j : Fin m) :
    Fin.cyclicOffset i j = 1 ↔ j = finRotate m i := by
  -- Translate the numerical offset into addition by one in `Fin m`.
  rw [Fin.cyclicOffset_eq_sub_val]
  constructor
  · intro h
    have hone : (j - i : Fin m) = 1 := by
      apply Fin.ext
      simpa [Fin.val_one', Nat.mod_eq_of_lt hm] using h
    have hadd := congrArg (fun z : Fin m ↦ z + i) hone
    simpa [finRotate_apply, add_comm] using hadd
  · rintro rfl
    rw [finRotate_apply, add_comm, add_sub_cancel_right]
    simp [Nat.mod_eq_of_lt hm]
