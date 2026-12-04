module

public import Mathlib.Order.Monotone.Basic
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Data.Set.Lattice

public section

/-- A sequence in a preorder is antitone if and only if each successor term is at most
its predecessor. -/
theorem antitone_nat_iff_succ_le {α : Type*} [Preorder α] {f : ℕ → α} :
    Antitone f ↔ ∀ n : ℕ, f (n + 1) ≤ f n := by
  exact ⟨fun hf n ↦ hf (Nat.le_succ n), antitone_nat_of_succ_le⟩

/-- The set of values of `f` above a point `x` in the preorder. -/
@[expose] def upperSetValues {α β : Type*} [Preorder α] (f : α → β) (x : α) :
    Set β :=
  { z : β | ∃ y : α, x ≤ y ∧ z = f y }

/-- A larger base point yields a smaller upper-set value set. -/
lemma upperSetValues_antitone {α β : Type*} [Preorder α] {f : α → β} :
    Antitone (upperSetValues f) := by
  intro x x' hxx' z hz
  rcases hz with ⟨y, hy, rfl⟩
  exact ⟨y, le_trans hxx' hy, rfl⟩

/-- The upper-set infimum is bounded above by `f`. -/
lemma sInf_upperSetValues_le {α β : Type*} [Preorder α] [CompleteLattice β] {f : α → β} (x : α) :
    sInf (upperSetValues f x) ≤ f x := by
  refine sInf_le ?_
  exact ⟨x, le_rfl, rfl⟩

/-- The upper-set infimum is monotone. -/
lemma monotone_sInf_upperSetValues {α β : Type*} [Preorder α] [CompleteLattice β] {f : α → β} :
    Monotone (fun x => sInf (upperSetValues f x)) := by
  intro x x' hxx'
  have hsubset : upperSetValues f x' ⊆ upperSetValues f x :=
    upperSetValues_antitone (f := f) hxx'
  exact sInf_le_sInf hsubset

/-- Any monotone minorant of `f` lies below the upper-set infimum. -/
lemma le_sInf_upperSetValues_of_monotone {α β : Type*} [Preorder α] [CompleteLattice β] {f : α → β}
    {h : α → β}
    (hle : ∀ x : α, h x ≤ f x) (hmono : Monotone h) :
    ∀ x : α, h x ≤ sInf (upperSetValues f x) := by
  intro x
  refine le_sInf ?_
  intro z hz
  rcases hz with ⟨y, hy, rfl⟩
  exact le_trans (hmono hy) (hle y)
