import Shared

namespace SunTriangular

theorem sharedPair {c : ℤ} {n p b i j d : ℕ}
    (hp : (p:ℤ) ∣ c) (hab : p.Coprime b) (h : sunPowerMod c n (p*b))
    (hi : 2 ≤ i) (hij : i < j) (hj : j ≤ n)
    (hd : j*(j-1) = i*(i-1) + 2*d) (he : c^d ≡ 1 [ZMOD (b:ℤ)]) : False := by
  apply h.2 i j (by omega) hij hj
  rw [Nat.cast_mul]
  apply (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hab)).mp
  have hz (l : ℕ) (hl : 2 ≤ l) : sunPowerValue c l ≡ 0 [ZMOD (p:ℤ)] := by
    simpa using tailZero (k := 1) hp hl
  refine ⟨(hz i hi).trans (hz j (by omega)).symm, ?_⟩
  rw [sunPowerValue, sunPowerValue, hd, Nat.add_mul_div_left _ _ (by decide : 0 < 2), pow_add]
  simpa using (he.mul_left (c^(i*(i-1)/2))).symm

theorem sharedFactor {c : ℤ} {n p b a v : ℕ}
    (hp : (p:ℤ) ∣ c) (hab : p.Coprime b) (h : sunPowerMod c n (p*b))
    (hv : 0 < v) (ha : v < a ∨ a+1 < v)
    (he : c^((2*a+1)*v) ≡ 1 [ZMOD (b:ℤ)]) : n ≤ a+v := by
  by_contra! hn
  let j := a+v+1
  rcases ha with ha|ha
  · let i := a-v+1
    have hd : j*(j-1) = i*(i-1) + 2*((2*a+1)*v) := by
      unfold i j
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
      zify [ha.le]
      ring
    exact sharedPair hp hab h (i := i) (j := j) (by unfold i; omega)
      (by unfold i j; omega) (by unfold j; omega) hd he
  · let i := v-a
    have hd : j*(j-1) = i*(i-1) + 2*((2*a+1)*v) := by
      unfold i j
      rw [Nat.add_sub_cancel, Nat.sub_sub]
      zify [show a ≤ v by omega,show a+1 ≤ v by omega]
      ring
    exact sharedPair hp hab h (i := i) (j := j) (by unfold i; omega)
      (by unfold i j; omega) (by unfold j; omega) hd he

theorem sharedEven {c : ℤ} {n p b a v : ℕ}
    (hp : (p:ℤ) ∣ c) (hab : p.Coprime b) (h : sunPowerMod c n (p*b))
    (hn : 9 ≤ n) (ha : 1 ≤ a) (hv : 2 ≤ v)
    (he : c^((2*a+1)*v) ≡ 1 [ZMOD (b:ℤ)]) : 2*n ≤ (2*a+1)*v := by
  by_cases ht : v < a ∨ a+1 < v
  · have h₁ := sharedFactor hp hab h (by omega) ht he
    have h₂ := Nat.mul_le_mul (show 1 ≤ 2*a-1 by omega) (show 1 ≤ v-1 by omega)
    zify [show 1 ≤ 2*a by omega,show 1 ≤ v by omega] at h₂ h₁ ⊢
    nlinarith
  · have he' : c^((2*a+1)*(2*v)) ≡ 1 [ZMOD (b:ℤ)] := by
      rw [show (2*a+1)*(2*v) = (2*a+1)*v*2 by ring,pow_mul]
      simpa using he.pow 2
    have h₁ := sharedFactor hp hab h (by omega) (Or.inr (by omega)) he'
    by_cases hv' : v ≤ 2
    · omega
    · have h₂ := Nat.mul_le_mul (show 5 ≤ 2*a+1 by omega) (show 3 ≤ v by omega)
      have h₃ := Nat.mul_le_mul (show 0 ≤ a-2 by omega) (show 0 ≤ v-3 by omega)
      zify [show 2 ≤ a by omega,show 3 ≤ v by omega] at h₁ h₂ h₃ ⊢
      nlinarith

theorem powerTwoSeparator {c : ℤ} {n b k : ℕ} (hb : 0 < b)
    (hc : c.natAbs.Coprime b) (he : ord c b = 2^k) (hn : n ≤ 2^k) :
    sunPowerMod c n b := by
  refine ⟨hb, ?_⟩
  intro i j hi hij hj h
  have hxy : i*(i-1)/2 ≤ j*(j-1)/2 := by gcongr
  have hd := ordEq hxy hc h
  rw [he] at hd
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
  have hdiv : 2^(k+1) ∣ (j-i)*(j+i-1) := by
    rw [hdiff, pow_succ']
    exact Nat.mul_dvd_mul_left _ hd
  have hodd : Odd (j-i) ∨ Odd (j+i-1) := by simp only [Nat.odd_iff]; omega
  have aux (u v : ℕ) (hu : Odd u) (hv : 0 < v) (hv' : v < 2^(k+1))
      (hd' : 2^(k+1) ∣ u*v) : False := by
    have hcop : u.Coprime (2^(k+1)) := Nat.prime_two.coprime_pow_of_not_dvd (by
      rw [Nat.odd_iff] at hu
      omega)
    exact (not_le_of_gt hv') (Nat.le_of_dvd hv (hcop.symm.dvd_of_dvd_mul_left hd'))
  have he' : 2^(k+1) = 2 * 2^k := by rw [pow_succ']
  rcases hodd with hu|hu
  · exact aux _ _ hu (by omega) (by omega) hdiv
  · rw [mul_comm] at hdiv
    exact aux _ _ hu (by omega) (by omega) hdiv

theorem sharedUnitBound {c : ℤ} {n p b : ℕ}
    (hp : (p:ℤ) ∣ c) (hp' : 2 ≤ p) (hab : p.Coprime b)
    (h : sunPowerLeast c n (p*b)) (hn : 9 ≤ n)
    (hc : c.natAbs.Coprime b) : 4*n ≤ p*b := by
  have hb : 0 < b := Nat.pos_of_mul_pos_left h.1.1
  have hlen := tailLength (n := n) (b := b) (k := 1) hp (by omega) (by simpa using hab) (by simpa using h.1)
  have hd := ordPos hc hb
  have hφ := ordDvd.mpr (totientPeriod hc)
  have hlt := Nat.totient_lt b (by omega)
  have hle := Nat.le_of_dvd (Nat.totient_pos.mpr hb) hφ
  have hn' : n ≤ ord c b := by
    have ht := sharedPeriod (k := 1) hp (by simpa using hab) (by simpa using h.1)
      (ordDvd.mp (dvd_refl (ord c b))) hd
    rcases ht with ht|ht
    · exact ht
    · have he : c^(2*ord c b) ≡ 1 [ZMOD (b:ℤ)] := ordDvd.mp (dvd_mul_left _ _)
      have ht' := sharedPeriod (k := 1) hp (by simpa using hab) (by simpa using h.1)
        he (by omega)
      omega
  have hbound : 2*n ≤ b := by
    obtain ⟨k,u,hu,he⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
    by_cases hu1 : u = 1
    · have he' : ord c b = 2^k := by simpa [hu1] using he
      have hs := powerTwoSeparator (n := n) hb hc he' (by omega)
      have hmin := h.2 hs
      nlinarith
    by_cases hk : k = 0
    · subst k
      simp only [pow_zero, one_mul] at he
      obtain ⟨q,hq⟩ := hφ
      have hq' : 2 ≤ q := by
        have heven := Nat.totient_even (show 2 < b by omega)
        by_contra! ht
        have hpq : 0 < q := Nat.pos_of_mul_pos_left (hq ▸ Nat.totient_pos.mpr hb)
        have : q = 1 := by omega
        rw [this,mul_one,he] at hq
        have heven' : Even u := hq ▸ heven
        obtain ⟨a,ha⟩ := hu
        obtain ⟨z,hz⟩ := heven'
        omega
      have hm := Nat.mul_le_mul_left (ord c b) hq'
      omega
    · obtain ⟨a,ha⟩ := hu
      have hv : 2 ≤ 2^k := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k by omega)
      have he' : c^((2*a+1)*2^k) ≡ 1 [ZMOD (b:ℤ)] := by
        rw [mul_comm, ← ha, ← he]
        exact ordDvd.mp (dvd_refl _)
      have h₂ := sharedEven hp hab h.1 hn (by omega) hv he'
      rw [mul_comm (2*a+1), ← ha, ← he] at h₂
      omega
  exact (show 4*n ≤ 2*b by omega).trans (Nat.mul_le_mul_right b hp')

theorem sharedBoth {c : ℤ} {n m : ℕ} (hn : 9 ≤ n) (h : sunPowerMod c n m)
    (hm : m < 4*n) (hc2 : 2 ∣ c.natAbs) (hc3 : 3 ∣ c.natAbs)
    (hm2 : 2 ∣ m) (hm3 : 3 ∣ m) : False := by
  have h0 := h.1.ne'
  let k := m.factorization 2
  let b := m / 2^k
  let q := b/3
  have eq := Nat.ordProj_mul_ordCompl_eq_self m 2
  change 2^k*b = m at eq
  have hk := Nat.prime_two.factorization_pos_of_dvd h0 hm2
  have hbnd := smallShared hn h hm (by decide : Nat.Prime 2) hc2 hm2
  have hk' : k ≤ 2 := by rcases hbnd with h'|h' <;> omega
  have h3 : m.factorization 3 = 1 := by
    rcases smallShared hn h hm (by decide : Nat.Prime 3) hc3 hm3 with h'|h' <;> omega
  have h2b : ¬ 2 ∣ b := Nat.not_dvd_ordCompl Nat.prime_two h0
  have h3b : 3 ∣ b := by
    rw [← eq] at hm3
    rcases (show Nat.Prime 3 by decide).dvd_mul.mp hm3 with he|he
    · have := (show Nat.Prime 3 by decide).dvd_of_dvd_pow he
      omega
    · exact he
  have eqb : 3*q = b := Nat.mul_div_cancel' h3b
  have eqm : (2^k*3)*q = m := by rw [mul_assoc,eqb,eq]
  have h2q : ¬ 2 ∣ q := fun he => h2b (eqb ▸ dvd_mul_of_dvd_right he 3)
  have h3q : ¬ 3 ∣ q := by
    intro he
    have ht : 3^2 ∣ m := by rw [← eqm,pow_succ,pow_one,mul_assoc,mul_left_comm]; exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right he _)
    have h' := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 3) h0).mp ht
    omega
  have hcop : (2^k*3).Coprime q := Nat.Coprime.mul_left
    ((Nat.prime_two.coprime_pow_of_not_dvd h2q).symm)
    ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr h3q)
  have hz (i : ℕ) (hi : 3 ≤ i) : sunPowerValue c i ≡ 0 [ZMOD ((2^k*3:ℕ):ℤ)] := by
    rw [Nat.cast_mul]
    apply (Int.modEq_and_modEq_iff_modEq_mul (by
      simp
      exact ((Nat.prime_two.coprime_pow_of_not_dvd (by decide : ¬ 2 ∣ 3)).symm))).mp
    refine ⟨tailZero (Int.natCast_dvd.mpr hc2) (by omega), ?_⟩
    simpa using (tailZero (p := 3) (k := 1) (Int.natCast_dvd.mpr hc3) (show 2 ≤ i by omega))
  rw [← eqm] at h hm
  have he := tailCount (k := 2) hz hcop h
  have h6 : 6 ≤ 2^k*3 := Nat.mul_le_mul_right 3 (by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have hle := Nat.mul_le_mul h6 he
  omega

theorem compositeBound {c : ℤ} {n m : ℕ} (hc : 1 < |c|)
    (h₁ : ¬ c ≡ 3 [ZMOD 8]) (h₂ : ¬ -c ≡ 3 [ZMOD 8])
    (hn : c.natAbs + 1 < n) (h : sunPowerLeast c n m) (hcomp : ¬m.Prime) :
    4*n ≤ m := by
  by_contra! hm
  have hn' : 9 ≤ n := by
    by_contra! hh
    obtain ⟨q,hq,hp⟩ := prime_through_eight hc h₁ h₂ hn (by omega)
    rw [← h.unique hq] at hp
    exact hcomp hp
  have hnot := smallComposite hc h₁ h₂ hn h hm hcomp
  obtain ⟨p,hp,hpc,hpm⟩ : ∃ p, p.Prime ∧ p ∣ c.natAbs ∧ p ∣ m := by
    rcases hnot with h'|h'
    · exact ⟨2,by decide,h'⟩
    · exact ⟨3,by decide,h'⟩
  let k := m.factorization p
  let b := m / p^k
  have eq : p^k*b = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hk := hp.factorization_pos_of_dvd h.1.1.ne' hpm
  have hab : (p^k).Coprime b := (hp.coprime_pow_of_not_dvd
    (Nat.not_dvd_ordCompl hp h.1.1.ne')).symm
  have hb : c.natAbs.Coprime b := by
    by_contra nh
    obtain ⟨q,hq,hqc,hqb⟩ := Nat.Prime.not_coprime_iff_dvd.mp nh
    have hqm := hqb.trans (eq ▸ dvd_mul_left b (p^k))
    have hne : q ≠ p := by
      rintro rfl
      exact Nat.not_dvd_ordCompl hp h.1.1.ne' hqb
    have hq' := smallShared hn' h.1 hm hq hqc hqm
    have hp' := smallShared hn' h.1 hm hp hpc hpm
    rcases hp' with ⟨rfl,_⟩|⟨rfl,_⟩
    · rcases hq' with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact hne rfl
      · exact sharedBoth hn' h.1 hm hpc hqc hpm hqm
    · rcases hq' with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact sharedBoth hn' h.1 hm hqc hpc hqm hpm
      · exact hne rfl
  have hp' := smallShared hn' h.1 hm hp hpc hpm
  rw [← eq] at hm h
  by_cases hk1 : k = 1
  · rw [hk1,pow_one] at hab h hm
    exact (not_le_of_gt hm) (sharedUnitBound (Int.natCast_dvd.mpr hpc) hp.two_le hab h hn' hb)
  · rcases hp' with ⟨rfl,hk'⟩|⟨rfl,hk'⟩
    · have hk2 : k = 2 := by omega
      rw [hk2] at hab h hm
      exact (not_le_of_gt hm) (sharedFour (by exact Int.natCast_dvd.mpr hpc) hab h.1 hb hn')
    · exact hk1 hk'

theorem primeIfSmall {c : ℤ} {n m : ℕ} (hc : 1 < |c|)
    (h₁ : ¬ c ≡ 3 [ZMOD 8]) (h₂ : ¬ -c ≡ 3 [ZMOD 8])
    (hn : c.natAbs + 1 < n) (h : sunPowerLeast c n m) (hm : m < 4*n) :
    m.Prime := by
  by_contra hcomp
  exact (not_le_of_gt hm) (compositeBound hc h₁ h₂ hn h hcomp)

theorem upperBoundFails : sunPowerLeast 2 9 47 ∧ 4*9 ≤ (47:ℕ) ∧ Nat.Prime 47 := by
  refine ⟨least_of_certificate (by decide) ?_, by decide, by decide⟩
  decide

end SunTriangular
