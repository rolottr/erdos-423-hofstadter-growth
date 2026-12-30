import Hofstadter.Count
import Hofstadter.Scales

open Finset Filter Asymptotics
namespace Erdos423

def Enough (a : ℕ → ℕ) (C n : ℕ) := ∀ x : ℕ, C*n^7 ≤ x → n^5 ≤ (D a x).card

namespace IsHofstadterSeq
variable {a : ℕ → ℕ} (ha : IsHofstadterSeq a)
include ha

lemma low_span {n N C m : ℕ} (hN : 16384 ≤ N) (hn : N^216 ≤ n)
    (ih : ∀ z < n, Enough a C z) (hm : 1 ≤ m) (hm' : m ≤ N^454) :
    P a m ≤ m*(C*(32*m*N^182)) := by
  obtain ⟨r,hr,hr'⟩ := fifth hm
  have hrN : r ≤ N^91 := by
    apply (power_mono (d := 5) (by decide)).le_iff_le.mp
    rw [← pow_mul]
    calc
      _ ≤ 32*m := hr'
      _ ≤ N*N^454 := Nat.mul_le_mul (by omega) hm'
      _ = N^(91*5) := by ring
  have hrn : r < n := hrN.trans_lt ((Nat.pow_lt_pow_right (by omega : 1 < N)
    (by decide : 91 < 216)).trans_le hn)
  have he := ih r hrn (C*r^7) le_rfl
  have ham := ha.term_of_count hm (hr.trans he)
  refine (ha.P_upper m).trans (Nat.mul_le_mul_left m (ham.trans (Nat.mul_le_mul_left C ?_)))
  calc
    _ = r^5 * r^2 := by ring
    _ ≤ 32*m * (N^91)^2 := by gcongr
    _ = _ := by ring

lemma high_step {n N C x i : ℕ} (hN : 16384 ≤ N) (hn : N^216 ≤ n)
    (ih : ∀ z < n, Enough a C z) (hx : C*N^1512 ≤ x) (hi : 1 ≤ i) (hp : P a i ≤ x) :
    128*N^629*a i ≤ x := by
  have hsmall : N^126 < n :=
    (Nat.pow_lt_pow_right (by omega : 1 < N) (by decide : 126 < 216)).trans_le hn
  have he : N^630 * a i ≤ 4*x := by
    rcases le_total (C*(N^126)^7) (a i) with h|h
    · have hcount := ih (N^126) hsmall (a i) h
      rw [← pow_mul] at hcount
      exact (Nat.mul_le_mul_right _ hcount).trans
        ((ha.mass i hi).trans (Nat.mul_le_mul_left 4 hp))
    · calc
        _ ≤ N^630 * (C*(N^126)^7) := Nat.mul_le_mul_left _ h
        _ = C*N^1512 := by ring
        _ ≤ x := hx
        _ ≤ _ := by omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  calc
    _ = 512*N^629*a i := by ring
    _ ≤ N*N^629*a i := by gcongr; omega
    _ = N^630*a i := by ring
    _ ≤ _ := he

lemma high_only {x L J : ℕ} (_hx : 0 < x)
    (hlo : x ≤ 2*P a (L+1)) (hhi : P a (L+J) ≤ x) :
    J ≤ (D a x).card := by
  rw [← card_range J]
  apply card_le_card_of_injOn (fun i => P a (L+1+i))
  · intro i hi
    have hr := ha.P_mono.monotone (show L+1+i ≤ L+J by have := mem_range.mp hi; omega)
    have hl := ha.P_mono.monotone (show L+1 ≤ L+1+i by omega)
    have := ha.mem_D (show 0 < L+1+i by omega) (hr.trans hhi) (by rw [P_zero]; omega)
    simpa using this
  · intro i _ j _ he
    exact Nat.add_left_cancel (ha.P_mono.injective he)

lemma induction_step {n N C : ℕ} (hc : 0 < C) (hN : 2^1080 ≤ N)
    (hn : N^216 ≤ n) (hn' : n < (N+1)^216)
    (ih : ∀ z < n, Enough a C z) : Enough a C n := by
  intro x hx
  have hb : 16384 ≤ N := by omega
  have hp : 0 < N := by omega
  have hn0 : 0 < n := lt_of_lt_of_le (pow_pos hp _) hn
  have hx0 : 0 < x := lt_of_lt_of_le (Nat.mul_pos hc (pow_pos hn0 _)) hx
  have hs : C*N^1512 ≤ x := by
    calc
      _ = C*(N^216)^7 := by rw [← pow_mul]
      _ ≤ C*n^7 := by gcongr
      _ ≤ _ := hx
  obtain ⟨R,hR,hu,hl,_⟩ := ha.prefix_cut hx0
  have hstep : ∀ i, 1 ≤ i → i ≤ R → 128*N^629*a i ≤ x :=
    fun i hi hi' => ha.high_step hb hn ih hs hi ((ha.P_mono.monotone hi').trans hu)
  have htop : 3*x ≤ 4*P a R := by
    have h₁ := hstep R hR le_rfl
    have h₂ := ha.next R hR
    have hl' : 128*a R ≤ x := (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right _ (pow_pos hp 629))).trans h₁
    rw [P_step] at hl
    omega
  obtain ⟨L,J,hj,he,hlo,hT⟩ := ha.high_window (pow_pos hp 629) hx0 htop hstep
  rw [← he] at hu
  rcases le_or_gt (n^5) J with h|h
  · exact h.trans (ha.high_only hx0 hlo hu)
  obtain ⟨m,hm,hm',hmJ,hmJ'⟩ :=
    choose_low hb hn0 (scales hn hn' hN) hj (by omega)
  obtain ⟨hs₁,hs₂⟩ := span_bounds hb hs hj hT hmJ' (ha.low_span hb hn ih hm hm')
  obtain ⟨h₁,h₂⟩ := cost_bounds hb hj
  have := ha.many (pow_pos hp 205) hx0 hu hlo hs₁ hs₂ h₁ h₂
  omega

theorem local_power : ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, Enough a C n := by
  let Q : ℕ := 2^1080
  let m := (Q^216)^5
  let C := 12*P a m + 1
  have hc : 0 < C := Nat.succ_pos _
  refine ⟨C,hc,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · intro x _
      simp
    rcases le_or_gt n (Q^216) with h|h
    · intro x hx
      have he := (Nat.le_mul_of_pos_right C (show 0 < n^7 by positivity)).trans hx
      exact (Nat.pow_le_pow_left h 5).trans (ha.starter m x (hc.trans_le he)
        (le_trans (Nat.le_succ _) he))
    obtain ⟨N,hN,hN'⟩ := cut (power_mono (d := 216) (by decide)) (x := n) (by simp)
    have hq : Q < N+1 := (power_mono (d := 216) (by decide)).lt_iff_lt.mp (h.trans hN')
    exact ha.induction_step hc (show Q ≤ N by omega) hN hN' ih

theorem growth_nat : ∃ B : ℕ, ∀ n : ℕ, 1 ≤ n → a n ^ 5 ≤ B * n ^ 7 := by
  obtain ⟨C,_,hC⟩ := ha.local_power
  refine ⟨C^5*32^7,?_⟩
  intro n hn
  obtain ⟨r,hr,hr'⟩ := fifth hn
  have h := ha.term_of_count hn (hr.trans (hC r (C*r^7) le_rfl))
  calc
    _ ≤ (C*r^7)^5 := Nat.pow_le_pow_left h _
    _ = C^5*(r^5)^7 := by ring
    _ ≤ C^5*(32*n)^7 := by gcongr
    _ = _ := by ring

end IsHofstadterSeq
end Erdos423
