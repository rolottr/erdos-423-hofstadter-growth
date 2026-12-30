import Hofstadter.Core

open Finset
namespace Erdos423.IsHofstadterSeq
variable {a : ℕ → ℕ} (ha : IsHofstadterSeq a)
include ha

/-- Cut below x, with enough slack even before a polynomial bound is known. -/
lemma prefix_cut {x : ℕ} (hx : 1 ≤ x) :
    ∃ R, 1 ≤ R ∧ P a R ≤ x ∧ x < P a (R+1) ∧ x ≤ 3*P a R := by
  obtain ⟨R,hR,hr⟩ := cut ha.P_mono (x := x) (by simp)
  have he : 1 ≤ R := by
    by_contra! h
    rw [show R = 0 by omega, P_step, P_zero, zero_add, ha.1] at hr
    omega
  have hn := ha.next R he
  have hp : a R ≤ P a R := by
    have := P_step (a := a) (R-1)
    rw [Nat.sub_add_cancel he] at this
    omega
  rw [P_step] at hr
  exact ⟨R,he,hR,by rw [P_step]; exact hr,by omega⟩

lemma starter (m x : ℕ) (hx : 1 ≤ x) (h : 12*P a m ≤ x) :
    m ≤ (D a x).card := by
  obtain ⟨R,_,hR,_,hl⟩ := ha.prefix_cut hx
  rw [← card_range m]
  apply card_le_card_of_injOn (fun i => P a R-P a i)
  · intro i hi
    have := ha.P_mono (mem_range.mp hi)
    exact ha.mem_D (ha.P_mono.lt_iff_lt.mp (by omega : P a i < P a R)) hR (by omega)
  · intro i hi j hj he
    have := ha.P_mono (mem_range.mp hi)
    have := ha.P_mono (mem_range.mp hj)
    change P a R - P a i = P a R - P a j at he
    exact ha.P_mono.injective (by omega)

omit ha in
private lemma telescope {x r k e g : ℕ} (hr : 0 < r)
    (ih : 8*e*(r+k) ≤ x*k) (hg : 8*g*(r+(k+1))^2 ≤ x*r) :
    8*(e+g)*(r+(k+1)) ≤ x*(k+1) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < r+k by omega)
  have hh : 8*g*(r+(k+1))*(r+k) ≤ x*r := calc
    _ ≤ 8*g*(r+(k+1))*(r+(k+1)) := by gcongr; omega
    _ = 8*g*(r+(k+1))^2 := by ring
    _ ≤ _ := hg
  nlinarith only [hh,Nat.mul_le_mul_right (r+(k+1)) ih]

/-- A weighted suffix via a finite telescoping inequality, without harmonic losses. -/
lemma high_window {x R r : ℕ} (hr : 0 < r) (hx : 0 < x)
    (hu : 3*x ≤ 4*P a R) (hb : ∀ i, 1 ≤ i → i ≤ R → 128*r*a i ≤ x) :
    ∃ L J, r ≤ J ∧ L+J = R ∧ x ≤ 2*P a (L+1) ∧
      x*r ≤ 32*a (L+1)*J^2 := by
  by_contra! bad
  have aux : ∀ k ≤ R, 8*(P a R-P a (R-k))*(r+k) ≤ x*k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      specialize ih (by omega)
      let L := R-(k+1)
      have he : L+(k+1) = R := Nat.sub_add_cancel hk
      rw [show R-k = L+1 by omega] at ih
      have hh := ha.P_mono.monotone (show L+1 ≤ R by omega)
      have hL : x ≤ 2*P a (L+1) := by
        have h' : 8*(P a R-P a (L+1)) ≤ x := by
          apply Nat.le_of_mul_le_mul_right _ (show 0 < r+k by omega)
          exact ih.trans (Nat.mul_le_mul_left x (by omega))
        omega
      have hg : 8*a (L+1)*(r+(k+1))^2 ≤ x*r := by
        rcases le_or_gt r (k+1) with h|h
        · have hb' := bad L (k+1) h he hL
          calc
            _ ≤ 8*a (L+1)*(2*(k+1))^2 := by gcongr; omega
            _ = 32*a (L+1)*(k+1)^2 := by ring
            _ ≤ _ := hb'.le
        · calc
            _ ≤ 8*a (L+1)*(2*r)^2 := by gcongr; omega
            _ = (32*r*a (L+1))*r := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith only [hb (L+1) (by omega) (by omega), Nat.zero_le (r*a (L+1))])
      have hz := P_step (a := a) L
      have hm : P a R - P a (R-(k+1)) = P a R-P a (L+1)+a (L+1) := by
        change P a R - P a L = _
        omega
      rw [hm]
      exact telescope hr ih hg
  have h := aux R le_rfl
  rw [Nat.sub_self,P_zero,Nat.sub_zero] at h
  have h' : 8*P a R ≤ x := Nat.le_of_mul_le_mul_right
    (h.trans (Nat.mul_le_mul_left x (by omega))) (show 0 < r+R by omega)
  omega

end Erdos423.IsHofstadterSeq
