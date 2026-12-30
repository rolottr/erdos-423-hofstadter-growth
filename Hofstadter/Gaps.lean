import Hofstadter.Growth

open Finset
namespace Erdos423.IsHofstadterSeq
variable {a : ℕ → ℕ} (ha : IsHofstadterSeq a)
include ha

/-- Only use local power at a term, with that term as the top of the interval. -/
theorem prefix_step : ∃ B : ℕ, ∀ i x : ℕ, 1 ≤ x → P a i ≤ x → a (i+1)^12 ≤ B*x^7 := by
  obtain ⟨C,hC,h⟩ := ha.local_power
  let B := 2^12*C^5*64^7*4^7
  refine ⟨B,?_⟩
  intro i x hx hi
  rcases Nat.eq_zero_or_pos i with rfl|hp
  · rw [zero_add,ha.1,one_pow]
    unfold B
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  let d := (D a (a i)).card
  have hd : 1 ≤ d := by
    apply card_pos.mpr
    have h₀ := ha.le_apply i hp
    exact ⟨a i,mem_image.mpr ⟨i,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hp,h₀⟩,le_rfl,by omega⟩,rfl⟩⟩
  obtain ⟨z,hz,hz'⟩ := fifth (show 1 ≤ d+1 by omega)
  have he : a i ≤ C*z^7 := by
    by_contra! hbad
    have : z^5 ≤ d := h z (a i) hbad.le
    omega
  have hcount : a i^5 ≤ C^5*64^7*d^7 := by
    calc
      _ ≤ (C*z^7)^5 := Nat.pow_le_pow_left he _
      _ = C^5*(z^5)^7 := by ring
      _ ≤ C^5*(64*d)^7 := by gcongr; omega
      _ = _ := by ring
  have hmass : d*a i ≤ 4*x := (ha.mass i hp).trans (Nat.mul_le_mul_left _ hi)
  calc
    _ ≤ (2*a i)^12 := Nat.pow_le_pow_left (ha.next i hp) _
    _ = 2^12*a i^5*a i^7 := by ring
    _ ≤ 2^12*(C^5*64^7*d^7)*a i^7 := by gcongr
    _ = 2^12*C^5*64^7*(d*a i)^7 := by ring
    _ ≤ 2^12*C^5*64^7*(4*x)^7 := by gcongr
    _ = _ := by unfold B; ring

/-- Every positive integer has a larger term nearby. -/
theorem forward : ∃ K : ℕ, ∀ x : ℕ, 1 ≤ x →
    ∃ n : ℕ, 1 ≤ n ∧ x < a n ∧ (a n-x)^144 ≤ K*x^49 := by
  obtain ⟨B,hB⟩ := ha.prefix_step
  refine ⟨B^19,?_⟩
  intro x hx
  obtain ⟨r,hr,hr'⟩ := cut ha.P_mono (x := x) (by simp)
  let d := P a (r+1)-x
  have hd : 1 ≤ d := by unfold d; omega
  have hd' : d ≤ a (r+1) := by unfold d; rw [P_step]; omega
  obtain ⟨i,hi,hi'⟩ := cut ha.P_mono (x := d-1) (by simp)
  have hl : P a i < d := by omega
  have hir : i < r+1 := ha.P_mono.lt_iff_lt.mp (hl.trans_le (Nat.sub_le _ _))
  obtain ⟨n,hn,hn'⟩ := ha.occurs hir
  have hx' : x < a n := by unfold d at hl; omega
  have he : a n-x ≤ a (i+1) := by
    rw [P_step] at hi'
    unfold d at *
    omega
  refine ⟨n,hn,hx',?_⟩
  calc
    _ ≤ a (i+1)^144 := Nat.pow_le_pow_left he _
    _ = (a (i+1)^12)^12 := by rw [← pow_mul]
    _ ≤ (B*a (r+1)^7)^12 := Nat.pow_le_pow_left
      (hB i _ (hd.trans hd') (hl.le.trans hd')) _
    _ = B^12*(a (r+1)^12)^7 := by ring
    _ ≤ B^12*(B*x^7)^7 := by gcongr; exact hB r x hx hr
    _ = _ := by ring

theorem gaps : ∃ K : ℕ, ∀ n : ℕ, 1 ≤ n →
    (a (n+1)-a n)^144 ≤ K*(a n)^49 := by
  obtain ⟨K,hK⟩ := ha.forward
  refine ⟨K,?_⟩
  intro n hn
  obtain ⟨m,hm,hlt,hle⟩ := hK (a n) (hn.trans (ha.le_apply n hn))
  have h := ha.mono (by omega : 1 ≤ n+1) ((ha.lt_iff_lt hn hm).mp hlt)
  exact (Nat.pow_le_pow_left (Nat.sub_le_sub_right h (a n)) 144).trans hle

end Erdos423.IsHofstadterSeq
