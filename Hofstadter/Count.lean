import Hofstadter.Moves
import Hofstadter.Core

open Finset
namespace Erdos423.IsHofstadterSeq
variable {a : ℕ → ℕ} (ha : IsHofstadterSeq a)
include ha

lemma step_lower (L v d : ℕ) :
    d * a (L+1) ≤ P a (L+1+v+d) - P a (L+1+v) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, P_step, Nat.succ_mul]
    have := ha.mono (show 1 ≤ L+1 by omega) (show L+1 ≤ L+1+v+d+1 by omega)
    have := ha.P_mono.monotone (show L+1+v ≤ L+1+v+d by omega)
    omega

lemma many {L M J K t x : ℕ} (ht : 0 < t) (_hx : 0 < x)
    (hi : P a (L+J) ≤ x) (hlo : x ≤ 2*P a (L+1)) (hsmall : 4*P a M ≤ x)
    (hspan : P a M ≤ K * a (L+1))
    (h₁ : 4*K*t^2 ≤ J) (h₂ : 12*K ≤ t) :
    J*M ≤ 2*(D a x).card := by
  classical
  let S := range J ×ˢ range M
  let H := fun v => P a (L+1+v)
  let F := fun p : ℕ × ℕ => H p.1 - P a p.2
  have prop : ∀ p ∈ S, P a p.2 < H p.1 ∧ F p ∈ D a x := by
    intro p hp
    obtain ⟨hu,hi'⟩ := mem_product.mp hp
    rw [mem_range] at hu hi'
    have hL := ha.P_mono.monotone (show L+1 ≤ L+1+p.1 by omega)
    have hR := ha.P_mono.monotone (show L+1+p.1 ≤ L+J by omega)
    have hP := ha.P_mono hi'
    have hs : P a p.2 < P a (L+1+p.1) := by omega
    exact ⟨hs,ha.mem_D (ha.P_mono.lt_iff_lt.mp hs) (by omega) (by omega)⟩
  let lag := fun d v => H (v+d)-H v
  let R := fun d => S.filter fun p => ∃ j < M, P a p.2 = P a j + lag d p.1
  have bound : ∀ d ∈ Icc 1 K, (R d).card*t ≤ M*t^3+3*J*M := by
    intro d hd
    have hl : StrictMono (lag d) := by
      intro i j h
      unfold lag H
      rw [← Nat.add_assoc, ← Nat.add_assoc (L+1) j d]
      exact ha.P_lag d (mem_Icc.mp hd).1 (show L+1+i < L+1+j by omega)
    have hw : ∀ p ∈ R d, ∃ j < M, P a p.2 = P a j + lag d p.1 :=
      fun _ h => (mem_filter.mp h).2
    choose! f hf he using hw
    refine move_count (P := P a) ⟨ha.P_mono,ha.P_lag⟩ hl ht (R d) f ?_
    intro p hp
    obtain ⟨h,h'⟩ := mem_product.mp (mem_filter.mp hp).1
    exact ⟨mem_range.mp h,mem_range.mp h',hf p hp,he p hp⟩
  let B := (Icc 1 K).biUnion fun d =>
    (R d).image (fun p => (p.1+d,p.2))
  have bnd : B.card*t ≤ K*(M*t^3+3*J*M) := by
    calc
      _ ≤ (∑ d ∈ Icc 1 K, ((R d).image (fun p => (p.1+d,p.2))).card)*t :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ ∑ _d ∈ Icc 1 K, (M*t^3+3*J*M) := by
        rw [sum_mul]
        exact sum_le_sum fun d hd =>
          (Nat.mul_le_mul_right _ card_image_le).trans (bound d hd)
      _ = _ := by simp
  have away : ∀ p ∈ S, ∀ q ∈ S, F p = F q → q.1 < p.1 → p ∈ B := by
    intro p hp q hq he hlt
    let d := p.1-q.1
    have hd : q.1+d = p.1 := Nat.add_sub_of_le hlt.le
    have hp' := (prop p hp).1
    have hq' := (prop q hq).1
    have hh : H q.1 < H p.1 := ha.P_mono (Nat.add_lt_add_left hlt _)
    have hl : lag d q.1 = H p.1-H q.1 := by unfold lag; rw [hd]
    unfold F at he
    have he' : P a p.2 = P a q.2 + lag d q.1 := by omega
    have hM := mem_range.mp (mem_product.mp hp).2
    have hM' := mem_range.mp (mem_product.mp hq).2
    have hK : d ≤ K := by
      have hh' : d*a (L+1) ≤ lag d q.1 := by
        unfold lag H
        rw [← Nat.add_assoc]
        exact ha.step_lower L q.1 d
      have hsm := ha.P_mono hM
      exact Nat.le_of_mul_le_mul_right (by omega : d*a (L+1) ≤ K*a (L+1))
        (lt_of_lt_of_le (by omega) (ha.le_apply (L+1) (by omega)))
    refine mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨by unfold d; omega,hK⟩,
      mem_image.mpr ⟨(q.1,p.2),mem_filter.mpr ⟨mem_product.mpr
        ⟨(mem_product.mp hq).1,(mem_product.mp hp).2⟩,q.2,hM',he'⟩,?_⟩⟩
    exact Prod.ext hd rfl
  have left : (S \ B).card ≤ (D a x).card := by
    apply card_le_card_of_injOn F
    · intro p hp
      exact (prop p (mem_sdiff.mp hp).1).2
    · intro p hp q hq he
      obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
      obtain ⟨hq,hq'⟩ := mem_sdiff.mp hq
      rcases lt_trichotomy p.1 q.1 with h|h|h
      · exact (hq' (away q hq p hp he.symm h)).elim
      · have hh := (prop p hp).1
        have hh' := (prop q hq).1
        unfold F at he
        rw [h] at he hh
        exact Prod.ext h (ha.P_mono.injective (by omega))
      · exact (hp' (away p hp q hq he h)).elim
  have hb : 2*B.card ≤ J*M := by
    apply Nat.le_of_mul_le_mul_right _ ht
    have hA := Nat.mul_le_mul_right (M*t) h₁
    have hB := Nat.mul_le_mul_left (J*M) h₂
    nlinarith only [bnd,hA,hB]
  have hcard : S.card = J*M := by simp [S]
  have := card_le_card_sdiff_add_card (s := S) (t := B)
  omega

end Erdos423.IsHofstadterSeq
