import PowerTwo
import Mathlib.Tactic

namespace SunTriangular

theorem differenceCollision {c : ℤ} {n m i j d : ℕ}
    (h : sunPowerMod c n m) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n)
    (hd : j*(j-1) = i*(i-1) + 2*d) (he : c^d ≡ 1 [ZMOD (m:ℤ)]) : False := by
  apply h.2 i j hi hij hj
  rw [sunPowerValue, sunPowerValue, hd, Nat.add_mul_div_left _ _ (by decide : 0 < 2), pow_add]
  simpa using (he.mul_left (c^(i*(i-1)/2))).symm

theorem factorBound {c : ℤ} {n m u v : ℕ}
    (h : sunPowerMod c n m) (hu : Odd u) (hv : 0 < v)
    (he : c^(u*v) ≡ 1 [ZMOD (m:ℤ)]) : 2*n < u + 2*v + 1 := by
  by_contra! hn
  obtain ⟨a,rfl⟩ := hu
  let j := a+v+1
  by_cases ha : v ≤ a
  · let i := a-v+1
    have hd : j*(j-1) = i*(i-1) + 2*((2*a+1)*v) := by
      unfold i j
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
      zify [ha]
      ring
    exact differenceCollision h (i := i) (j := j) (by unfold i; omega)
      (by unfold i j; omega) (by unfold j; omega) hd he
  · let i := v-a
    have hd : j*(j-1) = i*(i-1) + 2*((2*a+1)*v) := by
      unfold i j
      rw [Nat.add_sub_cancel, Nat.sub_sub]
      zify [show a ≤ v by omega,show a+1 ≤ v by omega]
      ring
    exact differenceCollision h (i := i) (j := j) (by unfold i; omega)
      (by unfold i j; omega) (by unfold j; omega) hd he

theorem evenFactorBound {c : ℤ} {n m u v : ℕ} (h : sunPowerMod c n m)
    (hu : Odd u) (hu' : 3 ≤ u) (hv : 2 ≤ v)
    (he : c^(u*v) ≡ 1 [ZMOD (m:ℤ)]) : 2*n ≤ u*v := by
  have hh := factorBound h hu (by omega : 0 < v) he
  have h₁ : 1 ≤ (u-2)*(v-1) := Nat.mul_pos (by omega) (by omega)
  zify [show 2 ≤ u by omega,show 1 ≤ v by omega] at h₁
  have hh' : 2*n + 1 ≤ u+2*v := by obtain ⟨a,ha⟩ := hu; omega
  zify at hh' ⊢
  nlinarith


theorem periodBound {c : ℤ} {n m d : ℕ} (h : sunPowerMod c n m)
    (hd : 0 < d) (he : c^d ≡ 1 [ZMOD (m:ℤ)]) :
    (∃ k : ℕ, d = 2^k) ∨ 2*n ≤ d + 1 := by
  obtain ⟨k,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  by_cases h1 : u = 1
  · exact Or.inl ⟨k,by simp [h1]⟩
  right
  rw [mul_comm (2^k) u] at he ⊢
  by_cases hk : k = 0
  · subst k
    have hb := factorBound h hu (show 0 < 2^0 by decide) he
    simp only [pow_zero, mul_one] at hb ⊢
    obtain ⟨a,ha⟩ := hu
    omega
  · have huv : 3 ≤ u := by obtain ⟨a,ha⟩ := hu; omega
    have hv : 2 ≤ 2^k := by
      exact (show 2^1 ≤ 2^k from Nat.pow_le_pow_right (by decide) (by omega))
    exact (evenFactorBound h hu huv hv he).trans (Nat.le_succ _)


theorem totientPeriod {c : ℤ} {m : ℕ} (hc : c.natAbs.Coprime m) :
    c^m.totient ≡ 1 [ZMOD (m:ℤ)] := by
  have hu : IsUnit (c : ZMod m) := by
    have hu := (ZMod.isUnit_iff_coprime _ _).mpr hc
    rcases Int.natAbs_eq c with e|e
    · rw [e, Int.cast_natCast]
      exact hu
    · rw [e, Int.cast_neg, Int.cast_natCast]
      exact hu.neg
  obtain ⟨u,hu⟩ := hu
  apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
  rw [Int.cast_pow, Int.cast_one, ← hu]
  exact congrArg (fun v : (ZMod m)ˣ => (v : ZMod m)) (ZMod.pow_totient u)
theorem coprimePeriod {c : ℤ} {n m : ℕ} (h : sunPowerMod c n m)
    (hc : c.natAbs.Coprime m) : (∃ k : ℕ, m.totient = 2^k) ∨ 2*n ≤ m := by
  have he := totientPeriod hc
  have hφ := Nat.totient_pos.mpr h.1
  have h₁ := periodBound h hφ he
  have h₂ := length_le_modulus h
  by_cases hm : 1 < m
  · exact h₁.imp id (fun h' => h'.trans (Nat.totient_lt m hm))
  · left
    have : m = 1 := by have := h.1; omega
    exact ⟨0,by simp [this]⟩

theorem oddFactorPeriod {c : ℤ} {n m d u : ℕ} (h : sunPowerMod c n m)
    (hu : Odd u) (hu' : 3 ≤ u) (hd : u ∣ d) (hd' : 0 < d)
    (he : c^d ≡ 1 [ZMOD (m:ℤ)]) : 2*n + 1 ≤ u + 2*(d/u) := by
  have hv : 0 < d/u := Nat.div_pos (Nat.le_of_dvd hd' hd) (by omega)
  have hh := factorBound h hu hv (by rw [Nat.mul_div_cancel' hd]; exact he)
  obtain ⟨a,ha⟩ := hu
  omega

theorem coprimeOddFactor {c : ℤ} {n m u : ℕ} (h : sunPowerMod c n m)
    (hc : c.natAbs.Coprime m) (hu : Odd u) (hu' : 3 ≤ u) (hd : u ∣ m.totient) :
    2*n + 1 ≤ u + 2*(m.totient/u) := by
  apply oddFactorPeriod h hu hu' hd (Nat.totient_pos.mpr h.1)
  exact totientPeriod hc

theorem oddPrimePowerBound {c : ℤ} {n p k : ℕ} (hp : p.Prime) (hpo : 2 < p)
    (hk : 1 ≤ k) (h : sunPowerMod c n (p^(k+1))) (hc : c.natAbs.Coprime (p^(k+1))) :
    2*n + 1 ≤ p^k + 2*(p-1) := by
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have he := totientPeriod hc
  rw [Nat.totient_prime_pow_succ hp] at he
  exact oddFactorPeriod h (ho.pow) (by
    exact (show 3 ≤ p by omega).trans (by
      simpa using Nat.pow_le_pow_right (show 0 < p by omega) hk))
    (dvd_mul_right _ _) (Nat.mul_pos (pow_pos hp.pos _) (by omega)) he |>.trans_eq (by
      rw [Nat.mul_div_cancel_left _ (by have := hp.pos; positivity)])

theorem oddPrimeBound {c : ℤ} {n p k : ℕ} (hp : p.Prime) (hpo : 2 < p)
    (hk : 1 ≤ k) (hn : 4 ≤ n) (h : sunPowerMod c n (p^(k+1)))
    (hc : c.natAbs.Coprime (p^(k+1))) : 4*n ≤ p^(k+1) := by
  have hh := oddPrimePowerBound hp hpo hk h hc
  by_cases hp5 : 5 ≤ p
  swap
  · have ho := hp.odd_of_ne_two (by omega)
    have h3 : p = 3 := by obtain ⟨a,ha⟩ := ho; omega
    by_cases hk' : k = 1
    · simp [h3, hk'] at hh
      omega
    · have hpk : 3^2 ≤ p^k := by rw [h3]; exact Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ,h3]
      rw [h3] at hh hpk
      omega
  have hpk : p ≤ p^k := by simpa using Nat.pow_le_pow_right (show 0 < p by omega) hk
  have ht : 4*(p-1) ≤ 2 + (p-2)*p^k := by
    have h1 := Nat.add_le_add_left (Nat.mul_le_mul_left (p-2) hpk) 2
    have h2 : 4*(p-1) ≤ 2 + (p-2)*p := by
      have h3 : 0 ≤ (p-5)*(p-5) := Nat.zero_le _
      have h4 : (5:ℤ) ≤ p := by exact_mod_cast hp5
      zify [hp5,show 2 ≤ p by omega,show 1 ≤ p by omega] at h3 ⊢
      nlinarith
    exact h2.trans h1
  rw [pow_succ]
  zify [show 2 ≤ p by omega,show 1 ≤ p by omega] at ht hh ⊢
  nlinarith

theorem primePowerLeastBound {c : ℤ} {n p k : ℕ} (hc : 1 < |c|)
    (h₁ : ¬ c ≡ 3 [ZMOD 8]) (h₂ : ¬ -c ≡ 3 [ZMOD 8])
    (hn : c.natAbs + 1 < n) (hp : p.Prime) (hk : 2 ≤ k)
    (h : sunPowerLeast c n (p^k)) : 4*n ≤ p^k := by
  by_cases hs : n ≤ 8
  · obtain ⟨m,hm,hprime⟩ := prime_through_eight hc h₁ h₂ hn hs
    rw [← h.unique hm] at hprime
    exact (Nat.Prime.not_prime_pow hk hprime).elim
  by_cases hp2 : p = 2
  · subst p
    have hb := noSmallPowerTwo hc h₁ h₂ hn h
    omega
  by_cases hd : p ∣ c.natAbs
  · have hd' : (p:ℤ) ∣ c := Int.natCast_dvd.mpr hd
    have hb := divisorPowerBound (by omega) hp.two_le hd' h.1
    omega
  · have hu := (hp.coprime_iff_not_dvd.mpr hd).symm
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact oddPrimeBound hp (by have := hp.two_le; omega) (by omega) (by omega)
      h.1 (hu.pow_right _)

theorem excludePrimePowers {c : ℤ} {n p k m : ℕ} (hc : 1 < |c|)
    (h₁ : ¬ c ≡ 3 [ZMOD 8]) (h₂ : ¬ -c ≡ 3 [ZMOD 8])
    (hn : c.natAbs + 1 < n) (hp : p.Prime) (hk : 2 ≤ k)
    (h : sunPowerLeast c n (p^k)) (hs : sunPowerMod c n m) (hm : m < 4*n) : False :=
  (not_lt_of_ge ((primePowerLeastBound hc h₁ h₂ hn hp hk h).trans (h.2 hs))) hm

end SunTriangular
