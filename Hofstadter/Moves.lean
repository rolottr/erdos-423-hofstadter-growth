import Mathlib

open Finset
namespace Erdos423

/-- All positive lags of this prefix sequence have strictly increasing differences. -/
def Curved (P : ℕ → ℕ) :=
  StrictMono P ∧ ∀ d : ℕ, 0 < d → StrictMono (fun i => P (i+d) - P i)

private abbrev Pt := ℕ × ℕ
private def bucket (t i j : ℕ) := i/t+j/t

private lemma closePair {i j a b t : ℕ} (ht : 0 < t) (ha : a < i) (hb : b < j)
    (h : bucket t i j = bucket t a b) : i-a ≤ t ∧ j-b ≤ t := by
  unfold bucket at h
  have x := Nat.div_le_div_right (c := t) ha.le
  have y := Nat.div_le_div_right (c := t) hb.le
  have eq : i/t = a/t := by omega
  have eq' : j/t = b/t := by omega
  have h1 := Nat.mod_add_div i t
  have h2 := Nat.mod_add_div j t
  rw [eq] at h1
  rw [eq'] at h2
  have := Nat.mod_add_div a t
  have := Nat.mod_add_div b t
  have := Nat.mod_lt i ht
  have := Nat.mod_lt j ht
  omega

/-- Koch's short-move bound with a fixed lag encoded by a strictly increasing h. -/
theorem move_count {P h : ℕ → ℕ} (hp : Curved P) (hh : StrictMono h)
    {t J M : ℕ} (ht : 0 < t) (s : Finset Pt) (f : Pt → ℕ)
    (hs : ∀ p ∈ s, p.1 < J ∧ p.2 < M ∧ f p < M ∧ P p.2 = P (f p) + h p.1) :
    s.card * t ≤ M*t^3 + 3*J*M := by
  classical
  have hu : ∀ p ∈ s, ∀ q ∈ s, p.2 = q.2 → f p = f q → p = q := by
    intro p h₁ q h₂ he hf
    apply Prod.ext _ he
    apply hh.injective
    have := (hs p h₁).2.2.2
    have := (hs q h₂).2.2.2
    rw [he, hf] at *
    omega
  by_cases sm : M < t
  · have c : s.card ≤ M*M := by
      rw [← card_range M, ← card_product]
      apply card_le_card_of_injOn (fun p => (p.2, f p))
      · intro p h₁
        exact mem_product.mpr ⟨mem_range.mpr (hs p h₁).2.1, mem_range.mpr (hs p h₁).2.2.1⟩
      · intro p h₁ q h₂ e
        exact hu p h₁ q h₂ (congrArg Prod.fst e) (congrArg Prod.snd e)
    calc
      _ ≤ M*t*t := Nat.mul_le_mul_right _ (c.trans (Nat.mul_le_mul_left M sm.le))
      _ ≤ M*t*t*t := Nat.le_mul_of_pos_right _ ht
      _ ≤ _ := by ring_nf; omega
  let row (p : Pt) := (p.1, bucket t p.2 (f p))
  let good (p : Pt) := ∃ q ∈ s, row p = row q ∧ q.2 < p.2
  let G := s.filter good
  let B := s.filter (fun p => ¬ good p)
  have hc : G.card+B.card = s.card := card_filter_add_card_filter_not ..
  have bc : B.card ≤ J*(2*(M/t)+1) := by
    conv => rhs; lhs; rw [← card_range J]
    conv => rhs; rhs; rw [← card_range (2*(M/t)+1)]
    rw [← card_product]
    apply card_le_card_of_injOn row
    · intro p h₁
      obtain ⟨hJ,hM,hf,_⟩ := hs p (mem_filter.mp h₁).1
      have := Nat.div_le_div_right (c := t) hM.le
      have := Nat.div_le_div_right (c := t) hf.le
      exact mem_product.mpr ⟨mem_range.mpr hJ, mem_range.mpr (by simp only [row, bucket]; omega)⟩
    · intro p h₁ q h₂ e
      obtain ⟨hp',hn⟩ := mem_filter.mp h₁
      obtain ⟨hq',hk⟩ := mem_filter.mp h₂
      have h₃ : p.1 = q.1 := (Prod.mk.inj e).1
      rcases lt_trichotomy p.2 q.2 with he | he | he
      · exact (hk ⟨p,hp',e.symm,he⟩).elim
      · exact Prod.ext h₃ he
      · exact (hn ⟨q,hq',e,he⟩).elim
  have hw : ∀ p ∈ G, ∃ q ∈ s, row p = row q ∧ q.2 < p.2 := by
    intro p h₁
    exact (mem_filter.mp h₁).2
  choose! w hw using hw
  let u (p : Pt) := p.2 - (w p).2
  let v (p : Pt) := f p - f (w p)
  have prop : ∀ p ∈ G, p ∈ s ∧ u p ∈ Icc 1 t ∧ v p ∈ Icc 1 t ∧
      (w p).2 + u p = p.2 ∧ f (w p) + v p = f p ∧
      P (f (w p) + v p) - P (f (w p)) = P p.2 - P (w p).2 := by
    intro p h₁
    have h₀ := (mem_filter.mp h₁).1
    obtain ⟨hq,he,hlt⟩ := hw p h₁
    have e₁ : p.1 = (w p).1 := (Prod.mk.inj he).1
    have e₂ : bucket t p.2 (f p) = bucket t (w p).2 (f (w p)) := (Prod.mk.inj he).2
    have hl := (hs p h₀).2.2.2
    have hr := (hs _ hq).2.2.2
    rw [e₁] at hl
    have hstep := hp.1 hlt
    have hf : f (w p) < f p := hp.1.lt_iff_lt.mp (by omega)
    have hdiff := closePair ht hlt hf e₂
    have ev : f (w p) + v p = f p := Nat.add_sub_of_le hf.le
    refine ⟨h₀, mem_Icc.mpr ⟨by unfold u; omega, hdiff.1⟩,
      mem_Icc.mpr ⟨by unfold v; omega, hdiff.2⟩, Nat.add_sub_of_le hlt.le, ev, ?_⟩
    rw [ev]
    omega
  have gc : G.card ≤ M*t*t := by
    have hcard : ((range M ×ˢ Icc 1 t) ×ˢ Icc 1 t).card = M*t*t := by simp
    rw [← hcard]
    apply card_le_card_of_injOn (fun p => ((p.2, u p), v p))
    · intro p h₁
      obtain ⟨hs₁,hu₁,hv₁,_⟩ := prop p h₁
      exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (hs p hs₁).2.1, hu₁⟩,hv₁⟩
    · intro p h₁ q h₂ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨⟨ei,eu⟩,ev⟩ := he
      obtain ⟨hp₁,_,hv₁,hu₁,hv₂,hd₁⟩ := prop p h₁
      obtain ⟨hq₁,_,_,hu₂,hv₃,hd₂⟩ := prop q h₂
      have ew : (w p).2 = (w q).2 := by omega
      rw [ei,ew,ev] at hd₁
      have hx := (hp.2 (v q) (by have := (mem_Icc.mp hv₁).1; omega)).injective
        (show P (f (w p) + v q) - P (f (w p)) = P (f (w q) + v q) - P (f (w q))
          from hd₁.trans hd₂.symm)
      exact hu p hp₁ q hq₁ ei (by omega)
  have hb : (2*(M/t)+1)*t ≤ 3*M := by nlinarith [Nat.div_mul_le_self M t]
  calc
    _ = (G.card+B.card)*t := by rw [hc]
    _ ≤ (M*t*t+J*(2*(M/t)+1))*t := Nat.mul_le_mul_right _ (add_le_add gc bc)
    _ = M*t^3+J*((2*(M/t)+1)*t) := by ring
    _ ≤ M*t^3+J*(3*M) := by gcongr
    _ = _ := by ring

end Erdos423
