/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib
open Finset BigOperators Filter Asymptotics

namespace Erdos423

/-- `IsConsecutiveBlockSum a k m` means that $m$ equals the sum of at least two
    consecutive terms of the sequence $a$, using indices from $\{1, \ldots, k - 1\}$.
    That is, there exist $i, j$ with $1 \le i$, $i + 1 \le j$, $j \le k - 1$ such that
    $m = a(i) + a(i+1) + \cdots + a(j)$. -/
def IsConsecutiveBlockSum (a : ℕ → ℕ) (k : ℕ) (m : ℕ) : Prop :=
  ∃ i j : ℕ, 1 ≤ i ∧ i + 1 ≤ j ∧ j + 1 ≤ k ∧
    m = ∑ l ∈ Finset.Icc i j, a l

/-- The Hofstadter sequence (OEIS A005243): $a(1) = 1$, $a(2) = 2$, and for $k \ge 3$,
$a(k)$ is the least integer $> a(k-1)$ that equals the sum of at least two consecutive terms from
$\{a(1), \ldots, a(k-1)\}$. The sequence begins $1, 2, 3, 5, 6, 8, 10, 11, \ldots$. -/
def IsHofstadterSeq (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ a 2 = 2 ∧
  ∀ k : ℕ, 3 ≤ k →
    IsConsecutiveBlockSum a k (a k) ∧
    a (k - 1) < a k ∧
    ∀ m : ℕ, a (k - 1) < m → m < a k → ¬IsConsecutiveBlockSum a k m
/-- A Hofstadter sequence is strictly increasing from index `1` on. -/
theorem IsHofstadterSeq.strictMono {a : ℕ → ℕ} (ha : IsHofstadterSeq a) :
    StrictMono fun k => a (k + 1) := by
  obtain ⟨h1, h2, hk⟩ := ha
  refine strictMono_nat_of_lt_succ fun k => ?_
  show a (k + 1) < a (k + 1 + 1)
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · show a 1 < a 2
    omega
  · have := (hk (k + 2) (by omega)).2.1
    simpa using this

/-- A Hofstadter sequence satisfies `n ≤ a n` for `n ≥ 1`. -/
theorem IsHofstadterSeq.le_apply {a : ℕ → ℕ} (ha : IsHofstadterSeq a) (n : ℕ)
    (hn : 1 ≤ n) : n ≤ a n := by
  have h1 := ha.1
  induction n, hn using Nat.le_induction with
  | base => omega
  | succ k hk ih =>
    have := (IsHofstadterSeq.strictMono ha) (Nat.lt_succ_self (k - 1))
    simp only [show k - 1 + 1 = k by omega, show k - 1 + 1 + 1 = k + 1 by omega] at this
    omega

/-- For indices `≥ 1`, a Hofstadter sequence preserves and reflects `<`. -/
theorem IsHofstadterSeq.lt_iff_lt {a : ℕ → ℕ} (ha : IsHofstadterSeq a) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) :
    a i < a j ↔ i < j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [(IsHofstadterSeq.strictMono ha).lt_iff_lt]
  omega

def P (a : ℕ → ℕ) (n : ℕ) := ∑ k ∈ Ico 1 (n+1), a k

def indices (a : ℕ → ℕ) (x : ℕ) :=
  (Icc 1 x).filter (fun k => a k ≤ x ∧ x ≤ 4*a k)

def D (a : ℕ → ℕ) (x : ℕ) := (indices a x).image a

lemma cut {f : ℕ → ℕ} (h : StrictMono f) {x : ℕ} (h0 : f 0 ≤ x) :
    ∃ r, f r ≤ x ∧ x < f (r+1) := by
  have he : ∃ n, x < f n := ⟨x+1, lt_of_lt_of_le (Nat.lt_succ_self x) (h.id_le _)⟩
  have hm := Nat.find_spec he
  have hpos : 0 < Nat.find he := Nat.pos_of_ne_zero (by intro eq; rw [eq] at hm; omega)
  refine ⟨Nat.find he-1, le_of_not_gt (Nat.find_min he (by omega)), ?_⟩
  rwa [Nat.sub_add_cancel hpos]

namespace IsHofstadterSeq
variable {a : ℕ → ℕ} (ha : IsHofstadterSeq a)
include ha

lemma mono {i j : ℕ} (hi : 1 ≤ i) (h : i ≤ j) : a i ≤ a j := by
  rcases h.eq_or_lt with rfl | hh
  · exact le_rfl
  · exact ((ha.lt_iff_lt hi (by omega)).2 hh).le

lemma next (n : ℕ) (hn : 1 ≤ n) : a (n+1) ≤ 2*a n := by
  rcases eq_or_lt_of_le hn with rfl|h
  · rw [ha.1, ha.2.1]
  have hpos := ha.le_apply (n-1) (by omega)
  have hle := ha.mono (show 1 ≤ n-1 by omega) (show n-1 ≤ n by omega)
  by_contra! hbad
  apply (ha.2.2 (n+1) (by omega)).2.2 (a (n-1)+a n) (by simp; omega) (by omega)
  refine ⟨n-1,n,by omega,by omega,le_rfl,?_⟩
  rw [show Icc (n-1) n = {n-1,n} by ext; simp; omega, sum_pair (by omega : n-1 ≠ n)]

omit ha in
@[simp] lemma P_zero : P a 0 = 0 := by simp [P]

omit ha in
lemma P_step (n : ℕ) : P a (n+1) = P a n + a (n+1) := by
  unfold P
  rw [sum_Ico_succ_top (show 1 ≤ n+1 by omega)]

lemma P_mono : StrictMono (P a) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [P_step]
  have := ha.le_apply (n+1) (by omega)
  omega

lemma P_lag (d : ℕ) (hd : 0 < d) : StrictMono (fun i => P a (i+d) - P a i) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [show i+1+d=i+d+1 by omega,P_step,P_step i]
  have := (ha.lt_iff_lt (show 1 ≤ i+1 by omega) (show 1 ≤ i+d+1 by omega)).2
    (show i+1 < i+d+1 by omega)
  have := ha.P_mono (show i < i+d by omega)
  omega

lemma P_upper (m : ℕ) : P a m ≤ m*a m := by
  unfold P
  calc
    _ ≤ ∑ _k ∈ Ico 1 (m+1), a m :=
      sum_le_sum fun k hk => ha.mono (mem_Ico.mp hk).1 (by have := (mem_Ico.mp hk).2; omega)
    _ = _ := by simp

lemma occurs {i j : ℕ} (h : i < j) : ∃ n, 1 ≤ n ∧ a n = P a j-P a i := by
  have he : P a j-P a i = ∑ k ∈ Icc (i+1) j, a k := by
    have e := sum_Ico_consecutive a (show 1 ≤ i+1 by omega) (show i+1 ≤ j+1 by omega)
    rw [Ico_add_one_right_eq_Icc (i+1) j] at e
    unfold P
    omega
  rw [he]
  by_cases hh : j = i+1
  · exact ⟨j, by omega, by simp [hh]⟩
  let z := ∑ k ∈ Icc (i+1) j, a k
  have hz : a j < z := by
    have e : z = (∑ k ∈ Ico (i+1) j, a k) + a j := by
      unfold z
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_succ_top (by omega : i+1 ≤ j)]
    have le : a (i+1) ≤ ∑ k ∈ Ico (i+1) j, a k :=
      single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_Ico.mpr ⟨le_rfl,by omega⟩)
    have := ha.le_apply (i+1) (by omega)
    omega
  obtain ⟨r,hr,hr'⟩ := cut ha.strictMono (x := z) (by
    simp only [zero_add]
    exact (ha.mono le_rfl (show 1 ≤ j by omega)).trans hz.le)
  have hj : j < r+1+1 := (ha.lt_iff_lt (by omega) (by omega)).mp (hz.trans hr')
  refine ⟨r+1,by omega,hr.eq_or_lt.resolve_right fun he' => ?_⟩
  exact (ha.2.2 (r+1+1) (by omega)).2.2 z (by simpa using he') hr'
    ⟨i+1,j,by omega,by omega,by omega,rfl⟩

lemma mem_D {i j x : ℕ} (h : i < j) (hu : P a j ≤ x) (hl : x ≤ 4*(P a j-P a i)) :
    P a j-P a i ∈ D a x := by
  obtain ⟨n,hn,he⟩ := ha.occurs h
  have := ha.le_apply n hn
  exact mem_image.mpr ⟨n, mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,by omega⟩,by omega,by omega⟩,he⟩

lemma term_of_count {x m : ℕ} (hm : 1 ≤ m) (h : m ≤ (D a x).card) : a m ≤ x := by
  by_contra! he
  have hsub : indices a x ⊆ Ico 1 m := by
    intro k hk
    obtain ⟨hk,hu,_⟩ := mem_filter.mp hk
    refine mem_Ico.mpr ⟨(mem_Icc.mp hk).1, ?_⟩
    exact (ha.lt_iff_lt (mem_Icc.mp hk).1 hm).mp (hu.trans_lt he)
  have := h.trans (card_image_le.trans (card_le_card hsub))
  rw [Nat.card_Ico] at this
  omega

lemma mass (n : ℕ) (hn : 1 ≤ n) : (D a (a n)).card * a n ≤ 4 * P a n := by
  let I := indices a (a n)
  have sub : I ⊆ Ico 1 (n+1) := by
    intro k hk
    obtain ⟨hk,hu,_⟩ := mem_filter.mp hk
    have h₀ := (mem_Icc.mp hk).1
    refine mem_Ico.mpr ⟨h₀,?_⟩
    by_contra! he
    have := (ha.lt_iff_lt hn h₀).2 (by omega)
    omega
  calc
    _ ≤ I.card * a n := Nat.mul_le_mul_right _ card_image_le
    _ = ∑ _k ∈ I, a n := by simp
    _ ≤ ∑ k ∈ I, 4*a k := sum_le_sum fun _ hk => (mem_filter.mp hk).2.2
    _ = 4*∑ k ∈ I, a k := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left 4 (sum_le_sum_of_subset_of_nonneg sub (by intros; omega))

end IsHofstadterSeq
end Erdos423
