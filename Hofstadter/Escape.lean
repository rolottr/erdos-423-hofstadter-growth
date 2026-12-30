import Hofstadter.Core
import Hofstadter.Periodic

open Finset Hofstadter
namespace Erdos423.Escape
open IsHofstadterSeq

def phase (j : ℕ) :=
  if j%7 = 0 ∨ j%7 = 6 then 0 else
  if j%7 = 1 ∨ j%7 = 5 then 1 else
  if j%7 = 2 ∨ j%7 = 4 then 3 else 6

lemma phases (j : ℕ) :
    phase j = 0 ∨ phase j = 1 ∨ phase j = 3 ∨ phase j = 6 := by
  unfold phase
  split_ifs <;> simp

lemma formula (j : ℕ) :
    7*P (b 3) j + phase j = 4*j*(j+1) := by
  induction j with
  | zero => simp [phase]
  | succ j ih =>
    rw [P_step]
    have h : phase j + (j+1) = phase (j+1) + 7*((j+1+3)/7) := by
      unfold phase
      split_ifs <;> omega
    unfold b at *
    norm_num at *
    nlinarith only [ih,h]

lemma residue (j : ℕ) : P (b 3) j % 8 = phase j := by
  have he : (4*j*(j+1))%8 = 0 := by
    rcases Nat.even_or_odd j with ⟨k,h⟩|⟨k,h⟩
    · rw [show 4*j*(j+1) = 8*(k*(j+1)) by rw [h]; ring]
      simp
    · rw [show 4*j*(j+1) = 8*(j*(k+1)) by rw [h]; ring]
      simp
  rw [← formula j] at he
  have := phases j
  omega

def target : ℕ → ℕ
  | 0 => 0
  | k+1 => 64*target k+9

lemma target_ge (k : ℕ) : k ≤ target k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => rw [target]; omega

lemma target_mod {k : ℕ} (hk : 0 < k) : target k % 8 = 1 := by
  cases k with
  | zero => omega
  | succ k => rw [target]; omega

lemma square (k : ℕ) : 7*target k+1 = (8^k)^2 := by
  induction k with
  | zero => simp [target]
  | succ k ih =>
    rw [target,pow_succ (8:ℕ) k]
    nlinarith only [ih]

private lemma odd_factor {x y e : ℕ} (h : x*y = 2^e) (hx : Odd x) (hy : 0 < y) : x ≤ 1 := by
  have hc := (Nat.coprime_two_left.mpr hx).pow_left e
  have hd : 2^e ∣ y := hc.dvd_of_dvd_mul_left (by rw [h])
  have := Nat.le_of_dvd hy hd
  exact Nat.le_of_mul_le_mul_right (by rw [one_mul,h]; exact this) hy

theorem singleton {i j k : ℕ} (hk : 0 < k) (hij : i < j)
    (he : P (b 3) j = P (b 3) i + target k) : j = i+1 := by
  have h : phase j = phase i + 1 := by
    have := residue i
    have := residue j
    have := phases i
    have := phases j
    have := target_mod hk
    omega
  have e : (j-i)*(4*(j+i+1)) = 2^(3*k*2) := by
    rw [pow_mul,pow_mul,show (2:ℕ)^3 = 8 by decide, ← square]
    have eq : j-i+i = j := Nat.sub_add_cancel hij.le
    have ht : (j-i)*(4*(j+i+1)) + 4*i*(i+1) = 4*j*(j+1) := by
      nlinarith
    have hf := formula j
    rw [he,h] at hf
    have := formula i
    omega
  have e' : 4*(j-i)*(j+i+1) = 2^(3*k*2) := by rw [← e]; ring
  by_cases ho : (j-i)%2 = 1
  · have := odd_factor e (show Odd (j-i) from ⟨(j-i)/2,by omega⟩) (by omega)
    omega
  · rw [mul_comm] at e'
    have := odd_factor e' (show Odd (j+i+1) from ⟨(j+i+1)/2,by omega⟩) (by omega)
    omega

theorem obstruction_in_interval (X : ℕ) :
    ∃ n : ℕ, X < n ∧ n ≤ 64*X+9 ∧ (∃ i, b 3 i = n) ∧
      ∀ i j, i+2 ≤ j → P (b 3) j ≠ P (b 3) i + n := by
  have ex : ∃ k, X < target k := ⟨X+1,(Nat.lt_succ_self _).trans_le (target_ge _)⟩
  let k := Nat.find ex
  have h : X < target k := Nat.find_spec ex
  have hp : 0 < k := by
    by_contra! h0
    rw [show k = 0 by omega,target] at h
    omega
  have hprev : target (k-1) ≤ X := le_of_not_gt (Nat.find_min ex (show k-1 < k by omega))
  refine ⟨target k,h,?_,(image_iff _ _).mpr ?_,?_⟩
  · have ht := target.eq_2 (k-1)
    change target (k-1+1) = _ at ht
    rw [Nat.sub_add_cancel hp] at ht
    omega
  · change target k % 8 ≠ 4
    rw [target_mod hp]
    decide
  · intro i j hij he
    have := singleton hp (by omega : i < j) he
    omega

private lemma shift {a : ℕ → ℕ} {R S : ℕ} (ht : ∀ i, a (R+i+1) = b 3 (S+i+1))
    (j : ℕ) (hj : R ≤ j) :
    P a j + P (b 3) S = P a R + P (b 3) (S+(j-R)) := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have h := ht (j-R)
    rw [Nat.add_sub_of_le hj] at h
    rw [P_step, h, show S+(j+1-R)=S+(j-R)+1 by omega, P_step]
    omega

private lemma apart (k j : ℕ) (hk : 0 < k) :
    (8^k)^2 + 8^k ≤ (2*j+1)^2 ∨ (2*j+1)^2 + 8^k ≤ (8^k)^2 := by
  have hex : ∃ t : ℕ, 8^k=2*t := by
    cases k with
    | zero => omega
    | succ k => exact ⟨8^k*4, by rw [pow_succ]; ring⟩
  obtain ⟨t,ht⟩ := hex
  rcases le_or_gt (8^k) (2*j+1) with h|h
  · left
    have := Nat.pow_le_pow_left (by omega : 8^k+1 ≤ 2*j+1) 2
    nlinarith
  · right
    have := Nat.mul_le_mul_right (2*j+1) h.le
    have := Nat.mul_le_mul_left (8^k) (show 2*j+1+1 ≤ 8^k by omega)
    nlinarith

private lemma prefix_mono (a : ℕ → ℕ) : Monotone (P a) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [P_step]
  omega

/-- Only eventual representability is needed. The earlier finite prefix may be arbitrary. -/
theorem no_tail {a : ℕ → ℕ} (B R S : ℕ)
    (hg : ∀ k ≥ B, IsConsecutiveBlockSum a k (a k)) :
    ¬ ∀ i, a (R+i+1) = b 3 (S+i+1) := by
  intro ht
  let k := 7*P a R + 7*P (b 3) S + b 3 (S+B) + 10
  have hk : 0 < k := by unfold k; omega
  have hlarge : 7*P a R + 7*P (b 3) S + 6 < 8^k := by
    have hpow : k < 8^k := Nat.lt_pow_self (by decide : 1 < 8)
    exact lt_trans (by unfold k; omega) hpow
  have hlo : P a R < target k ∧ b 3 (S+B) < target k := by
    have := target_ge k
    unfold k at *
    omega
  obtain ⟨m,hm⟩ := (image_iff 3 (target k)).mpr (by
    change target k % 8 ≠ 4
    rw [target_mod hk]
    decide)
  have hm' : S+B < m := (b_strict 3).lt_iff_lt.mp (hm.symm ▸ hlo.2)
  have htail := ht (m-S-1)
  rw [show S+(m-S-1)+1=m by omega,hm] at htail
  obtain ⟨i,j,hi,hij,_,he⟩ := hg (R+(m-S-1)+1) (by omega)
  rw [htail] at he
  have heq : P a j = P a (i-1)+target k := by
    have h := sum_Ico_consecutive a hi (show i ≤ j+1 by omega)
    unfold P
    rw [Nat.sub_add_cancel hi, he, ← Ico_add_one_right_eq_Icc]
    exact h.symm
  have hj : R ≤ j := by
    by_contra! h
    have := prefix_mono a h.le
    omega
  have hsj := shift ht j hj
  rcases le_or_gt R (i-1) with h|h
  · have hsi := shift ht (i-1) h
    have := singleton hk (show S+(i-1-R) < S+(j-R) by omega)
      (by omega)
    omega
  · have h₀ := prefix_mono a h.le
    have hf := formula (S+(j-R))
    have hsq : 7*target k+1 = (8^k)^2 := square k
    have hform : 7*P (b 3) (S+(j-R)) + phase (S+(j-R)) + 1 =
        (2*(S+(j-R))+1)^2 := by nlinarith only [hf]
    have := phases (S+(j-R))
    have := apart k (S+(j-R)) hk
    omega

theorem greedy_no_tail {a : ℕ → ℕ} (ha : IsHofstadterSeq a) (R S : ℕ) :
    ¬ ∀ i, a (R+i+1) = b 3 (S+i+1) :=
  no_tail 3 R S fun k hk => (ha.2.2 k hk).1

end Erdos423.Escape
