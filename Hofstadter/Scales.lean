import Hofstadter.Window

namespace Erdos423

lemma power_mono {d : ℕ} (hd : 0 < d) : StrictMono (fun x : ℕ => x^d) :=
  fun _ _ h => Nat.pow_lt_pow_left h hd.ne'

lemma fifth {m : ℕ} (hm : 1 ≤ m) : ∃ r : ℕ, m ≤ r^5 ∧ r^5 ≤ 32*m := by
  obtain ⟨v,hv,hv'⟩ := cut (power_mono (d := 5) (by decide)) (x := m-1) (by simp)
  refine ⟨v+1,by omega,?_⟩
  rcases Nat.eq_zero_or_pos v with rfl|hp
  · simp; omega
  calc
    _ ≤ (2*v)^5 := by gcongr; omega
    _ = 32*v^5 := by ring
    _ ≤ _ := Nat.mul_le_mul_left 32 (by omega)

lemma scales {n N : ℕ} (_hn : N^216 ≤ n) (hn' : n < (N+1)^216)
    (hN : 2^1080 ≤ N) : n^5 ≤ N^1081 := by
  have h : 1 ≤ N := by omega
  calc
    _ ≤ ((2*N)^216)^5 := by gcongr; exact hn'.le.trans (by gcongr; omega)
    _ = 2^1080 * N^1080 := by rw [← pow_mul, mul_pow]
    _ ≤ N * N^1080 := by gcongr
    _ = _ := by ring

lemma choose_low {N J n : ℕ} (hN : 16384 ≤ N) (_hn : 0 < n)
    (hsize : n^5 ≤ N^1081) (hj : N^629 ≤ J) (hshort : J ≤ 2*n^5) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ N^454 ∧ 2*n^5 ≤ J*m ∧ J*m ≤ 4*N^1081 := by
  have hp : 0 < N := by omega
  have hjp : 0 < J := lt_of_lt_of_le (by positivity) hj
  let m := (2*n^5)/J + 1
  have hu : J*m ≤ 4*N^1081 := by
    unfold m
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm J]
    have := Nat.div_mul_le_self (2*n^5) J
    omega
  refine ⟨m, Nat.succ_pos _, ?_, ?_, hu⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < N^629 by positivity)
    calc
      _ ≤ J*m := Nat.mul_le_mul_right _ hj
      _ ≤ 4*N^1081 := hu
      _ ≤ N^2*N^1081 := by
        have h : 4 ≤ N^2 := by
          exact (show 4 ≤ 4^2 by decide).trans (Nat.pow_le_pow_left (by omega) _)
        gcongr
      _ = _ := by ring
  · have := Nat.mod_add_div (2*n^5) J
    have := Nat.mod_lt (2*n^5) hjp
    unfold m
    rw [Nat.mul_add, Nat.mul_one]
    omega

lemma span_bounds {N C m J x T V : ℕ} (hN : 16384 ≤ N)
    (hx : C*N^1512 ≤ x) (hj : N^629 ≤ J) (hT : x*N^629 ≤ 32*T*J^2)
    (hm : J*m ≤ 4*N^1081) (hv : V ≤ m*(C*(32*m*N^182))) :
    4*V ≤ x ∧ V ≤ N^204*T := by
  have hp : 0 < N := by omega
  have hjp : 0 < J := lt_of_lt_of_le (by positivity) hj
  have hw : 32*V*J^2 ≤ x*N^833 := by
    calc
      _ ≤ 32*(m*(C*(32*m*N^182)))*J^2 := by gcongr
      _ = 1024*C*(J*m)^2*N^182 := by ring
      _ ≤ 1024*C*(4*N^1081)^2*N^182 := by gcongr
      _ = (C*N^1512)*(16384*N^832) := by ring
      _ ≤ x*(N*N^832) := by gcongr
      _ = _ := by ring
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < J^2 by positivity)
    have h : N^833 ≤ J^2 := by
      calc
        _ ≤ N^(629*2) := Nat.pow_le_pow_right hp (by decide)
        _ = (N^629)^2 := pow_mul _ _ _
        _ ≤ _ := by gcongr
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right V (by decide : 4 ≤ 32))).trans
      (hw.trans (Nat.mul_le_mul_left _ h))
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < 32*J^2 by positivity)
    calc
      _ = 32*V*J^2 := by ring
      _ ≤ x*N^833 := hw
      _ = (x*N^629)*N^204 := by ring
      _ ≤ (32*T*J^2)*N^204 := Nat.mul_le_mul_right _ hT
      _ = _ := by ring

lemma cost_bounds {N J : ℕ} (hN : 16384 ≤ N) (hj : N^629 ≤ J) :
    4*N^204*(N^205)^2 ≤ J ∧ 12*N^204 ≤ N^205 := by
  have hp : 0 < N := by omega
  constructor
  · calc
      _ ≤ N*N^204*(N^205)^2 := by gcongr; omega
      _ = N^615 := by ring
      _ ≤ N^629 := Nat.pow_le_pow_right hp (by decide)
      _ ≤ _ := hj
  · calc
      _ ≤ N*N^204 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring

end Erdos423
