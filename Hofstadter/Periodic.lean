import Mathlib

open Finset Filter Asymptotics

namespace Hofstadter

/-- The parameter s is one less than the first omitted integer. -/
def b (s n : ℕ) := n + (n+s)/(2*s+1)

def fold (s r : ℕ) := if s ≤ r then r-s else s-1-r

def tri (i : ℕ) := i * (i+1)

def pos (s n : ℕ) := fold s ((n+s) % (2*s+1))

theorem pos_le (s n : ℕ) : pos s n ≤ s := by
  have := Nat.mod_lt (n+s) (by omega : 0 < 2*s+1)
  unfold pos fold
  split <;> omega

private theorem folded (s r : ℕ) :
    tri (fold s r) + 2*s*r + s = r*(r+1) + s*s := by
  unfold tri fold
  split
  · have h : r-s+s = r := by omega
    nlinarith
  · have h : s-1-r+1+r = s := by omega
    nlinarith

private theorem transition (s r : ℕ) (h : r < 2*s+1) :
    let u := (r+1) % (2*s+1)
    tri (fold s r) + 2*u = tri (fold s u) + 2*s := by
  dsimp
  rcases Nat.eq_or_lt_of_le (show r ≤ 2*s by omega) with rfl | hr
  · rw [Nat.mod_self]
    nlinarith only [folded s (2*s), folded s 0]
  · rw [Nat.mod_eq_of_lt (by omega : r+1 < 2*s+1)]
    nlinarith only [folded s r, folded s (r+1)]

private theorem remainder (s n : ℕ) :
    b s n + s = (n+s) % (2*s+1) + 2*(s+1)*((n+s)/(2*s+1)) := by
  unfold b
  nlinarith only [Nat.mod_add_div (n+s) (2*s+1)]

private theorem step (s n : ℕ) :
    tri (pos s n) + 2 * b s (n+1) =
      tri (pos s (n+1)) + 4*(s+1)*((n+1+s)/(2*s+1)) := by
  have h := transition s _ (Nat.mod_lt (n+s) (by omega : 0 < 2*s+1))
  have hr : ((n+s) % (2*s+1) + 1) % (2*s+1) = (n+1+s) % (2*s+1) := by
    rw [Nat.mod_add_mod, show n+s+1 = n+1+s by omega]
  dsimp only at h
  rw [hr] at h
  unfold pos
  nlinarith only [h, remainder s (n+1)]

private theorem block (s i j : ℕ) (hij : i ≤ j) :
    ∃ z, tri (pos s i) + 2*(∑ n ∈ Ico i j, b s (n+1)) =
      tri (pos s j) + 4*(s+1)*z := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨0, by simp⟩
  | succ j hj ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z+(j+1+s)/(2*s+1), ?_⟩
    rw [sum_Ico_succ_top hj]
    nlinarith only [hz, step s j]

private theorem distinct {s k i j : ℕ} (ht : s+1 = 2^k)
    (hij : i < j) (hj : j ≤ s) :
    ¬ tri i ≡ tri j [MOD 2*(s+1)] := by
  intro heq
  have hd : 2*(s+1) ∣ (j-i)*(j+i+1) := by
    have e : tri j = tri i + (j-i)*(j+i+1) := by
      unfold tri
      have := Nat.sub_add_cancel hij.le
      nlinarith
    rw [e] at heq
    simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp heq
  have hm : 2*(s+1) = 2^(k+1) := by rw [ht, pow_succ, mul_comm]
  rcases (show Odd (j-i) ∨ Odd (j+i+1) by
    unfold Odd
    by_cases h : (j-i)%2 = 1
    · exact Or.inl ⟨(j-i)/2, by omega⟩
    · exact Or.inr ⟨(j+i+1)/2, by omega⟩) with h | h
  · have hc : Nat.Coprime (2*(s+1)) (j-i) := by
      rw [hm]
      exact (Nat.coprime_two_left.mpr h).pow_left _
    have := Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_left hd)
    omega
  · have hc : Nat.Coprime (2*(s+1)) (j+i+1) := by
      rw [hm]
      exact (Nat.coprime_two_left.mpr h).pow_left _
    have := Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_right hd)
    omega

theorem noHole {s k i j : ℕ} (ht : s+1 = 2^k) (hij : i ≤ j) :
    (∑ n ∈ Ico i j, b s (n+1)) % (2*(s+1)) ≠ s+1 := by
  intro bad
  let x := ∑ n ∈ Ico i j, b s (n+1)
  obtain ⟨z, hz⟩ := block s i j hij
  let q := x / (2*(s+1))
  have hx : s+1 + 2*(s+1)*q = x := by
    change x % (2*(s+1)) = s+1 at bad
    conv => lhs; lhs; rw [← bad]
    exact Nat.mod_add_div _ _
  have eq : tri (pos s i) + 2*(s+1)*(1+2*q) =
      tri (pos s j) + 2*(s+1)*(2*z) := by
    change tri (pos s i) + 2*x = _ at hz
    nlinarith only [hx, hz]
  have hmod : tri (pos s i) ≡ tri (pos s j) [MOD 2*(s+1)] := by
    have h := congrArg (fun w => w % (2*(s+1))) eq
    simpa [Nat.ModEq] using h
  rcases lt_trichotomy (pos s i) (pos s j) with h|h|h
  · exact distinct ht h (pos_le s j) hmod
  · rw [h] at eq
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*(s+1)) (Nat.add_left_cancel eq)
    omega
  · exact distinct ht h (pos_le s i) hmod.symm

theorem b_zero (s : ℕ) : b s 0 = 0 := by
  unfold b
  rw [Nat.div_eq_of_lt (by omega : 0+s < 2*s+1)]

theorem b_strict (s : ℕ) : StrictMono (b s) := by
  intro i j h
  exact Nat.add_lt_add_of_lt_of_le h (Nat.div_le_div_right (by omega))

theorem image_iff (s x : ℕ) :
    (∃ n, b s n = x) ↔ x % (2*(s+1)) ≠ s+1 := by
  constructor
  · rintro ⟨n, rfl⟩
    intro bad
    have h := congrArg (fun x => x % (2*(s+1))) (remainder s n)
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by omega : 0 < 2*s+1)) (by omega : 2*s+1 < 2*(s+1)))] at h
    have he : (b s n+s) % (2*(s+1)) = 2*s+1 := by
      rw [Nat.add_mod, bad, Nat.mod_eq_of_lt (by omega : s < 2*(s+1)),
        Nat.mod_eq_of_lt (by omega : s+1+s < 2*(s+1))]
      omega
    have := Nat.mod_lt (n+s) (by omega : 0 < 2*s+1)
    omega
  · intro hn
    let r := x % (2*(s+1))
    let q := x / (2*(s+1))
    have hx : r + 2*(s+1)*q = x := Nat.mod_add_div _ _
    have hr : r < 2*(s+1) := Nat.mod_lt _ (by omega)
    change r ≠ s+1 at hn
    rcases lt_or_gt_of_ne hn with h | h
    · refine ⟨r + (2*s+1)*q, ?_⟩
      unfold b
      rw [show r+(2*s+1)*q+s = r+s+(2*s+1)*q by omega,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega : r+s < 2*s+1)]
      nlinarith
    · refine ⟨r-1+(2*s+1)*q, ?_⟩
      unfold b
      rw [show r-1+(2*s+1)*q+s = (r-(s+2))+(2*s+1)*(q+1) by
           rw [Nat.mul_add, Nat.mul_one]; omega,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega : r-(s+2) < 2*s+1)]
      have : r-1+1 = r := by omega
      nlinarith

theorem closed {s k : ℕ} (ht : s+1 = 2^k) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
    ∃ n, 1 ≤ n ∧ b s n = ∑ l ∈ Icc i j, b s l := by
  have he : (∑ n ∈ Ico (i-1) j, b s (n+1)) = ∑ n ∈ Icc i j, b s n := by
    simp_rw [Nat.add_comm _ 1]
    rw [sum_Ico_add, Nat.sub_add_cancel hi, Ico_add_one_right_eq_Icc]
  have h := noHole ht (show i-1 ≤ j by omega)
  rw [he] at h
  obtain ⟨n, hn⟩ := (image_iff _ _).mpr h
  refine ⟨n, ?_, hn⟩
  have hpos : 0 < b s i := by
    unfold b
    exact Nat.add_pos_left hi _
  have hle : b s i ≤ ∑ l ∈ Icc i j, b s l :=
    single_le_sum (f := b s) (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨le_rfl, hij⟩)
  by_contra! hlt
  rw [show n = 0 by omega, b_zero] at hn
  omega

theorem linearExcess (s : ℕ) :
    ¬ (fun n : ℕ => (b s n : ℝ) - n) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  intro h
  let p := 2*s+1
  have hp : 0 < p := by unfold p; omega
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (isLittleO_iff.mp h (show (0:ℝ) < 1 / (2*(p:ℝ)) by positivity))
  let m := N+1
  have hm : 0 < m := Nat.succ_pos _
  have hmul : N ≤ p*m := (Nat.le_succ N).trans (Nat.le_mul_of_pos_left _ hp)
  specialize hN (p*m) hmul
  have hb : b s (p*m) = p*m+m := by
    change p*m+(p*m+s)/p = _
    rw [Nat.add_comm (p*m) s, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt
        (show s < p by unfold p; omega), zero_add]
  rw [hb] at hN
  simp only [Nat.cast_add, Nat.cast_mul, add_sub_cancel_left, Real.norm_eq_abs,
    Nat.abs_cast, abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)*m)] at hN
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hN
  nlinarith

theorem dyadicCounterexample {s k : ℕ} (hs : 2 ≤ s) (ht : s+1 = 2^k) :
    b s 1 = 1 ∧ b s 2 = 2 ∧ StrictMono (b s) ∧
    (∀ i j : ℕ, 1 ≤ i → i ≤ j → ∃ n, 1 ≤ n ∧ b s n = ∑ l ∈ Icc i j, b s l) ∧
    ¬ (fun n : ℕ => (b s n : ℝ) - n) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  refine ⟨?_, ?_, b_strict s, closed ht, linearExcess s⟩
  · unfold b
    rw [Nat.div_eq_of_lt (show 1+s < 2*s+1 by omega)]
  · unfold b
    rw [Nat.div_eq_of_lt (show 2+s < 2*s+1 by omega)]

end Hofstadter
