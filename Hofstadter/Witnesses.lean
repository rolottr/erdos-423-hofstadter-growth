import Hofstadter.Core

open Finset
namespace Erdos423
open Classical

private def legal (f : ℕ → ℕ) (k x : ℕ) :=
  f (k-1) < x ∧ IsConsecutiveBlockSum f k x

private noncomputable def chooseTerm (f : ℕ → ℕ) (k : ℕ) :=
  if k < 3 then k else if h : ∃ x, legal f k x then Nat.find h else 1

private noncomputable def builder (k : ℕ) (past : (i : ℕ) → i < k → ℕ) :=
  chooseTerm (fun i => if h : i < k then past i h else 0) k

noncomputable def witness : ℕ → ℕ := Nat.strongRec (motive := fun _ => ℕ) builder

private noncomputable def prior (k i : ℕ) := if i < k then witness i else 0

private lemma eq_choose (k : ℕ) : witness k = chooseTerm (prior k) k := by
  unfold witness
  rw [Nat.strongRec_eq]
  unfold builder prior witness
  congr 1

private lemma first (i : ℕ) (hi : i < 3) : witness i = i := by
  rw [eq_choose,chooseTerm,ite_eq_left hi]

private lemma witness_pos (i : ℕ) (hi : 1 ≤ i) : 1 ≤ witness i := by
  rw [eq_choose,chooseTerm]
  split
  · exact hi
  split
  next h => exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (Nat.find_spec h).1)
  · exact le_rfl

private lemma agree {k x : ℕ} : IsConsecutiveBlockSum (prior k) k x ↔
    IsConsecutiveBlockSum witness k x := by
  unfold IsConsecutiveBlockSum
  have he : ∀ i j, j+1 ≤ k → (∑ l ∈ Icc i j, prior k l) = ∑ l ∈ Icc i j, witness l := by
    intro i j hj
    apply sum_congr rfl
    intro l hl
    have := (mem_Icc.mp hl).2
    exact ite_eq_left (by omega : l < k)
  constructor
  · rintro ⟨i,j,h₁,h₂,h₃,h₄⟩
    exact ⟨i,j,h₁,h₂,h₃,h₄.trans (he i j h₃)⟩
  · rintro ⟨i,j,h₁,h₂,h₃,h₄⟩
    exact ⟨i,j,h₁,h₂,h₃,h₄.trans (he i j h₃).symm⟩

theorem witness_spec : IsHofstadterSeq witness := by
  refine ⟨first 1 (by decide), first 2 (by decide), ?_⟩
  intro k hk
  have prev : prior k (k-1) = witness (k-1) := ite_eq_left (by omega)
  have ex : ∃ x, legal (prior k) k x := by
    refine ⟨witness (k-2)+witness (k-1), ?_, agree.mpr ?_⟩
    · have := witness_pos (k-2) (by omega)
      omega
    · refine ⟨k-2,k-1,by omega,by omega,by omega,?_⟩
      rw [show Icc (k-2) (k-1) = {k-2,k-1} by ext; simp; omega,
        sum_pair (by omega : k-2 ≠ k-1)]
  have he : witness k = Nat.find ex := by
    rw [eq_choose,chooseTerm,ite_eq_right (by omega),dite_eq_left ex]
  rw [he,← prev]
  have h := Nat.find_spec ex
  exact ⟨agree.mp h.2, h.1, fun m hm hlt hb => Nat.find_min ex hlt ⟨hm,agree.mpr hb⟩⟩

theorem nonvacuous : ∃ a : ℕ → ℕ, IsHofstadterSeq a := ⟨witness,witness_spec⟩

end Erdos423
