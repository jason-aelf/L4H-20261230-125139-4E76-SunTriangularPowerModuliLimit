import Short

namespace SunTriangular

theorem evenPeriodSharp {c : ℤ} {n m d : ℕ} (h : sunPowerMod c n m)
    (hd : 0 < d) (he : c^d ≡ 1 [ZMOD (m:ℤ)]) (hev : Even d)
    (hpow : ¬ ∃ k : ℕ, d = 2^k) :
    (∃ k : ℕ, d = 3*2^k ∧ 3*n ≤ d+3) ∨ 4*n ≤ d+6 := by
  obtain ⟨k,u,hu,hdu⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  have hu1 : u ≠ 1 := fun e => hpow ⟨k,by rw [hdu,e,mul_one]⟩
  have hk : 1 ≤ k := by
    by_contra! he'
    have hk' : k = 0 := by omega
    rw [hk',pow_zero,one_mul] at hdu
    obtain ⟨a,ha⟩ := hu
    obtain ⟨b,hb⟩ := hev
    omega
  have hv : 2 ≤ 2^k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  rw [mul_comm] at hdu
  have hbound := factorBound h hu (show 0 < 2^k by omega) (hdu ▸ he)
  obtain ⟨a,ha⟩ := hu
  by_cases h3 : u = 3
  · left
    exact ⟨k,by rw [hdu,h3],by rw [hdu,h3]; omega⟩
  · right
    have h₁ : 0 ≤ (u-4)*(2^k-2) := Nat.zero_le _
    rw [hdu]
    have hb : 2*n + 1 ≤ u + 2*2^k := by omega
    zify [show 4 ≤ u by omega,hv] at h₁ hb ⊢
    nlinarith

theorem mixedTotientPeriod {c : ℤ} {a b : ℕ} (hab : a.Coprime b)
    (hc : c.natAbs.Coprime (a*b)) :
    c^(a.totient.lcm b.totient) ≡ 1 [ZMOD ((a*b:ℕ):ℤ)] := by
  have hca := hc.of_dvd_right (dvd_mul_right a b)
  have hcb := hc.of_dvd_right (dvd_mul_left b a)
  rw [Nat.cast_mul]
  exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hab)).mp
    ⟨ordDvd.mp ((ordDvd.mpr (totientPeriod hca)).trans (Nat.dvd_lcm_left _ _)),
      ordDvd.mp ((ordDvd.mpr (totientPeriod hcb)).trans (Nat.dvd_lcm_right _ _))⟩

theorem mixedSix {c : ℤ} {n a b : ℕ} (h : sunPowerLeast c n (a*b))
    (ha : 2 < a) (hb : 2 < b) (hab : a.Coprime b) (hc : c.natAbs.Coprime (a*b))
    (hn : 3 ≤ n) : 6*n ≤ a*b + 6 := by
  let d := a.totient.lcm b.totient
  have hd : 0 < d := Nat.lcm_pos (Nat.totient_pos.mpr (by omega)) (Nat.totient_pos.mpr (by omega))
  have hdiv : (ord c a).lcm (ord c b) ∣ d := Nat.lcm_dvd
    ((ordDvd.mpr (totientPeriod (hc.of_dvd_right (dvd_mul_right a b)))).trans
      (Nat.dvd_lcm_left a.totient b.totient))
    ((ordDvd.mpr (totientPeriod (hc.of_dvd_right (dvd_mul_left b a)))).trans
      (Nat.dvd_lcm_right a.totient b.totient))
  have hnopow : ¬ ∃ k : ℕ, d = 2^k := by
    rintro ⟨k,hk⟩
    rw [hk] at hdiv
    have ha' := (Nat.dvd_lcm_left (ord c a) (ord c b)).trans hdiv
    have hb' := (Nat.dvd_lcm_right (ord c a) (ord c b)).trans hdiv
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha'
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hb'
    rcases le_total i j with hij|hij
    · exact incomparable h (by omega) hab (hc.of_dvd_right (dvd_mul_left b a))
        (by rw [hi,hj]; exact pow_dvd_pow _ hij)
    · rw [mul_comm a b] at h
      exact incomparable h (by omega) hab.symm (hc.of_dvd_right (dvd_mul_right a b))
        (by rw [hi,hj]; exact pow_dvd_pow _ hij)
  have hEven : Even d := even_iff_two_dvd.mpr
    ((even_iff_two_dvd.mp (Nat.totient_even ha)).trans (Nat.dvd_lcm_left _ _))
  have hl : 2*d ≤ (a-1)*(b-1) := lcmTotientBound ha hb
  have hle : (a-1)*(b-1) ≤ a*b := Nat.mul_le_mul (by omega) (by omega)
  rcases evenPeriodSharp h.1 hd (mixedTotientPeriod hab hc) hEven hnopow with ⟨_,_,ht⟩|ht <;> omega

theorem primeOrderSeparator {c : ℤ} {n m q : ℕ} (hm : 0 < m)
    (hc : c.natAbs.Coprime m) (hq : q.Prime)
    (hdiv : q ∣ ord c m) (hn : 2*n ≤ q+1) :
    sunPowerMod c n m := by
  refine ⟨hm, ?_⟩
  intro i j hi hij hj he
  have hxy : i*(i-1)/2 ≤ j*(j-1)/2 := by gcongr
  have hd := hdiv.trans (ordEq hxy hc he)
  have hmul (a : ℕ) : a*(a-1) % 2 = 0 := by
    rw [Nat.mul_mod]
    have h₁ : a % 2 = 0 ∨ (a-1) % 2 = 0 := by omega
    rcases h₁ with h₁|h₁ <;> simp [h₁]
  have hdiff : (j-i)*(j+i-1) = 2*(j*(j-1)/2 - i*(i-1)/2) := by
    have e : (j-i)*(j+i-1) = j*(j-1) - i*(i-1) := by
      have ht : i*(i-1) ≤ j*(j-1) := by gcongr
      zify [hi,hij.le,show 1 ≤ j by omega, show 1 ≤ j+i by omega, ht]
      ring
    rw [e]
    have h₁ := hmul i
    have h₂ := hmul j
    omega
  have hd' : q ∣ (j-i)*(j+i-1) := by rw [hdiff]; exact dvd_mul_of_dvd_right hd _
  rcases hq.dvd_mul.mp hd' with h₁|h₁
  · have := Nat.le_of_dvd (by omega : 0 < j-i) h₁
    omega
  · have := Nat.le_of_dvd (by omega : 0 < j+i-1) h₁
    omega

theorem safePrimeSeparator {c : ℤ} {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : p = 2*q+1) (hn : 2*n ≤ q+1) (hc : 1 < |c|) (hsize : c.natAbs+1 < n) :
    sunPowerMod c n p := by
  have hle : c.natAbs < p := by omega
  have hpos : 1 < c.natAbs := by exact_mod_cast (show (1:ℤ) < (c.natAbs:ℤ) by simpa using hc)
  have hu : c.natAbs.Coprime p := (hp.coprime_iff_not_dvd.mpr (fun hd =>
    (not_le_of_gt hle) (Nat.le_of_dvd (by omega) hd))).symm
  apply primeOrderSeparator hp.pos hu hq _ hn
  have hd := ordDvd.mpr (totientPeriod hu)
  rw [Nat.totient_prime hp, show p-1 = 2*q by omega] at hd
  by_contra hnd
  have hcop : (ord c p).Coprime q := (hq.coprime_iff_not_dvd.mpr hnd).symm
  have h₂ := hcop.dvd_of_dvd_mul_right hd
  have hpow := ordDvd.mp h₂
  have hm : c^2 ≡ 1 [ZMOD (p:ℤ)] := hpow
  have hmul : (p:ℤ) ∣ (c-1)*(c+1) := by
    rw [Int.modEq_iff_dvd] at hm
    convert dvd_neg.mpr hm using 1
    ring
  have hp' : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hp'.dvd_or_dvd hmul with h'|h'
  · have h' := Int.natCast_dvd.mp h'
    have hh := Nat.le_of_dvd (show 0 < (c-1).natAbs by omega) h'
    omega
  · have h' := Int.natCast_dvd.mp h'
    have hh := Nat.le_of_dvd (show 0 < (c+1).natAbs by omega) h'
    omega

theorem oddPowerSix {c : ℤ} {n p k : ℕ} (hp : p.Prime) (hpo : 2 < p)
    (hk : 1 ≤ k) (hn : 9 ≤ n) (h : sunPowerMod c n (p^(k+1)))
    (hc : c.natAbs.Coprime (p^(k+1))) : 6*n ≤ p^(k+1) + 6 := by
  have hh := oddPrimePowerBound hp hpo hk h hc
  by_cases hp3 : p = 3
  · subst p
    have hk' : 3 ≤ k := by
      by_contra! hl
      interval_cases k <;> norm_num at hh <;> omega
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
    rw [add_comm 1 l] at hk' h hc ⊢
    have he := totientPeriod hc
    rw [Nat.totient_prime_pow_succ hp] at he
    have he' : c^(3^l*6) ≡ 1 [ZMOD ((3^(l+1+1):ℕ):ℤ)] := by
      rw [show 3^l*6 = 3^(l+1)*(3-1) by ring]
      exact he
    have ht := factorBound h (show Odd (3^l) from (show Odd (3:ℕ) by decide).pow)
      (by decide : 0 < 6) he'
    have hl : 9 ≤ 3^l := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ l)
    rw [pow_succ,pow_succ]
    omega
  · have hp5 : 5 ≤ p := by
      obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
      omega
    have h₁ : 6*(p-1) ≤ 9 + (p-3)*p^k := by
      by_cases hk' : k = 1
      · subst k
        rw [pow_one] at hh ⊢
        have hp7 : 7 ≤ p := by obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega); omega
        have h₂ : 0 ≤ (p-7)*(p-2) := Nat.zero_le _
        have h₃ : (7:ℤ) ≤ p := by exact_mod_cast hp7
        zify [hp7,show 2 ≤ p by omega,show 3 ≤ p by omega,show 1 ≤ p by omega] at h₂ ⊢
        nlinarith
      · have hh' := Nat.pow_le_pow_right hp.pos (show 2 ≤ k by omega)
        have h₂ := Nat.mul_le_mul_left (p-3) hh'
        have h₃ : 6*(p-1) ≤ 9 + (p-3)*p^2 := by
          have h₄ : (5:ℤ) ≤ p := by exact_mod_cast hp5
          have h₅ : 0 ≤ (p-5)*p^2 := Nat.zero_le _
          zify [hp5,show 3 ≤ p by omega,show 1 ≤ p by omega] at h₅ ⊢
          nlinarith
        exact h₃.trans (add_le_add le_rfl h₂)
    rw [pow_succ]
    zify [show 3 ≤ p by omega,show 1 ≤ p by omega] at h₁ hh ⊢
    nlinarith

theorem coprimeSix {c : ℤ} {n m : ℕ} (hc : 1 < |c|)
    (h₁ : ¬ c ≡ 3 [ZMOD 8]) (h₂ : ¬ -c ≡ 3 [ZMOD 8])
    (hn : c.natAbs + 1 < n) (h : sunPowerLeast c n m)
    (hu : c.natAbs.Coprime m) (hm : ¬m.Prime) (hn9 : 9 ≤ n) : 6*n ≤ m+6 := by
  have hn' : 1 < c.natAbs := by exact_mod_cast (show (1:ℤ) < (c.natAbs:ℤ) by simpa using hc)
  have hm' := length_le_modulus h.1
  have hm0 : m ≠ 0 := by omega
  let p := m.minFac
  let k := m.factorization p
  let b := m / p^k
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hk : 0 < k := hp.factorization_pos_of_dvd hm0 (Nat.minFac_dvd m)
  have hb : 0 < b := Nat.ordCompl_pos p hm0
  have he : p^k * b = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hnd : ¬ p ∣ b := Nat.not_dvd_ordCompl hp hm0
  have hab : (p^k).Coprime b := (hp.coprime_pow_of_not_dvd hnd).symm
  by_cases hb1 : b = 1
  · rw [hb1,mul_one] at he
    rw [← he] at h hm ⊢
    have hk' : 2 ≤ k := by
      by_contra! hlt
      have : k = 1 := by omega
      rw [this,pow_one] at hm
      exact hm hp
    by_cases hp2 : p = 2
    · rw [hp2] at h ⊢
      have hh := noSmallPowerTwo hc h₁ h₂ hn h
      omega
    · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [hj] at h he ⊢
      exact oddPowerSix hp (by have := hp.two_le; omega) (by omega) hn9 h.1 (he ▸ hu)
  rw [← he] at h hu ⊢
  have ha : 2 ≤ p^k := by
    have hpk := Nat.pow_le_pow_right hp.pos hk
    rw [pow_one] at hpk
    exact hp.two_le.trans hpk
  by_cases ha2 : p^k = 2
  · rw [ha2] at h hu hab
    have hodd : Odd b := by
      rw [Nat.odd_iff]
      have hnd := Nat.prime_two.coprime_iff_not_dvd.mp hab
      omega
    have ho : c % 2 = 1 := by
      have hnd := Nat.prime_two.coprime_iff_not_dvd.mp (hu.of_dvd_right (dvd_mul_right 2 b)).symm
      have hnd' : ¬ (2:ℤ) ∣ c := fun hd => hnd (Int.natCast_dvd.mp hd)
      omega
    exact (twiceOddExcluded h hodd (hu.of_dvd_right (dvd_mul_left b 2)) ho).elim
  have hb2 : 2 < b := by
    by_contra! hle
    have hb' : b = 2 := by omega
    have hp' : p ≤ b := Nat.minFac_le_of_dvd (by omega : 2 ≤ b) (by
      rw [← he]
      exact dvd_mul_left _ _)
    have hp2 : p = 2 := by have := hp.two_le; omega
    exact hnd (by rw [hp2,hb'])
  exact mixedSix h (by omega) hb2 hab hu (by omega)

theorem primeOfCoprimeSafePrime {c : ℤ} {n m p q : ℕ} (hc : 1 < |c|)
    (h₁ : ¬ c ≡ 3 [ZMOD 8]) (h₂ : ¬ -c ≡ 3 [ZMOD 8])
    (hn : c.natAbs+1 < n) (hn9 : 9 ≤ n) (h : sunPowerLeast c n m)
    (hu : c.natAbs.Coprime m) (hp : p.Prime) (hq : q.Prime)
    (he : p = 2*q+1) (hl : 2*n ≤ q+1) (hh : p+6 < 6*n) : m.Prime := by
  by_contra hm
  have hs := safePrimeSeparator hp hq he hl hc hn
  have hbound := coprimeSix hc h₁ h₂ hn h hu hm hn9
  have hle := h.2 hs
  omega

theorem compositeSeparatorExample : sunPowerMod 2 11 58 ∧ ¬ Nat.Prime 58 := by
  exact ⟨(separates_iff 2 11 58).mp (by decide), by decide⟩

end SunTriangular
