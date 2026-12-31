import Period

namespace SunTriangular

noncomputable def ord (c : ℤ) (m : ℕ) := orderOf (c : ZMod m)

theorem ordDvd {c : ℤ} {m d : ℕ} :
    ord c m ∣ d ↔ c^d ≡ 1 [ZMOD (m:ℤ)] := by
  rw [ord, orderOf_dvd_iff_pow_eq_one, ← ZMod.intCast_eq_intCast_iff _ _ m,
    Int.cast_pow, Int.cast_one]

theorem ordPos {c : ℤ} {m : ℕ} (hc : c.natAbs.Coprime m) (hm : 0 < m) :
    0 < ord c m := by
  have hd := ordDvd.mpr (totientPeriod hc)
  exact Nat.pos_of_dvd_of_pos hd (Nat.totient_pos.mpr hm)

theorem ordEq {c : ℤ} {m i j : ℕ} (hi : i ≤ j) (hc : c.natAbs.Coprime m)
    (h : c^i ≡ c^j [ZMOD (m:ℤ)]) : ord c m ∣ j-i := by
  have hu : IsUnit (c : ZMod m) := by
    have hu := (ZMod.isUnit_iff_coprime _ _).mpr hc
    rcases Int.natAbs_eq c with e|e
    · rw [e, Int.cast_natCast]
      exact hu
    · rw [e, Int.cast_neg, Int.cast_natCast]
      exact hu.neg
  apply ordDvd.mpr
  apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
  rw [Int.cast_pow, Int.cast_one]
  have he := (ZMod.intCast_eq_intCast_iff _ _ m).mpr h
  rw [Int.cast_pow, Int.cast_pow, ← Nat.add_sub_of_le hi, pow_add] at he
  exact (hu.pow i).mul_left_cancel (by simpa using he.symm)


theorem factorSeparator {c : ℤ} {n a b : ℕ} (h : sunPowerMod c n (a*b))
    (hab : a.Coprime b) (hb : c.natAbs.Coprime b) (hd : ord c a ∣ ord c b) :
    sunPowerMod c n b := by
  refine ⟨Nat.pos_of_mul_pos_left h.1, fun i j hi hij hj he => h.2 i j hi hij hj ?_⟩
  let x := i*(i-1)/2
  let y := j*(j-1)/2
  have hxy : x ≤ y := by unfold x y; gcongr
  have hp := ordDvd.mp (hd.trans (ordEq hxy hb he))
  have ha : sunPowerValue c i ≡ sunPowerValue c j [ZMOD (a:ℤ)] := by
    change c^x ≡ c^y [ZMOD (a:ℤ)]
    rw [← Nat.add_sub_of_le hxy, pow_add]
    simpa using (hp.mul_left (c^x)).symm
  rw [Nat.cast_mul]
  exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hab)).mp ⟨ha,he⟩

theorem incomparable {c : ℤ} {n a b : ℕ} (h : sunPowerLeast c n (a*b))
    (ha : 1 < a) (hab : a.Coprime b) (hb : c.natAbs.Coprime b) :
    ¬ ord c a ∣ ord c b := by
  intro hd
  have hle := h.2 (factorSeparator h.1 hab hb hd)
  have hpos : 0 < b := Nat.pos_of_mul_pos_left h.1.1
  nlinarith

theorem mixedPeriod {c : ℤ} {n a b : ℕ} (h : sunPowerLeast c n (a*b))
    (ha : 1 < a) (hb : 1 < b) (hab : a.Coprime b) (hc : c.natAbs.Coprime (a*b)) :
    2*n ≤ (ord c a).lcm (ord c b) + 1 := by
  have hca := hc.of_dvd_right (dvd_mul_right a b)
  have hcb := hc.of_dvd_right (dvd_mul_left b a)
  have hp : 0 < (ord c a).lcm (ord c b) :=
    Nat.lcm_pos (ordPos hca (by omega)) (ordPos hcb (by omega))
  have he : c^((ord c a).lcm (ord c b)) ≡ 1 [ZMOD ((a*b:ℕ):ℤ)] := by
    rw [Nat.cast_mul]
    exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hab)).mp
      ⟨ordDvd.mp (Nat.dvd_lcm_left _ _),ordDvd.mp (Nat.dvd_lcm_right _ _)⟩
  rcases periodBound h.1 hp he with ⟨k,hk⟩|hd
  · have hda := Nat.dvd_lcm_left (ord c a) (ord c b)
    have hdb := Nat.dvd_lcm_right (ord c a) (ord c b)
    rw [hk] at hda hdb
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hda
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdb
    rcases le_total i j with hij|hij
    · exact (incomparable h ha hab hcb (by rw [hi,hj]; exact pow_dvd_pow _ hij)).elim
    · rw [mul_comm] at h
      exact (incomparable h hb hab.symm hca (by rw [hi,hj]; exact pow_dvd_pow _ hij)).elim
  · exact hd

theorem lcmTotientBound {a b : ℕ} (ha : 2 < a) (hb : 2 < b) :
    2 * a.totient.lcm b.totient ≤ (a-1)*(b-1) := by
  have ha' := Nat.totient_lt a (by omega)
  have hb' := Nat.totient_lt b (by omega)
  have hd : 2 ∣ a.totient.gcd b.totient :=
    Nat.dvd_gcd (even_iff_two_dvd.mp (Nat.totient_even ha))
      (even_iff_two_dvd.mp (Nat.totient_even hb))
  have hp := Nat.gcd_pos_of_pos_left b.totient (Nat.totient_pos.mpr (by omega : 0 < a))
  calc
    _ ≤ a.totient.gcd b.totient * a.totient.lcm b.totient :=
      Nat.mul_le_mul_right _ (Nat.le_of_dvd hp hd)
    _ = a.totient * b.totient := Nat.gcd_mul_lcm _ _
    _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)

theorem mixedBound {c : ℤ} {n a b : ℕ} (h : sunPowerLeast c n (a*b))
    (ha : 2 < a) (hb : 2 < b) (hab : a.Coprime b) (hc : c.natAbs.Coprime (a*b)) :
    4*n ≤ a*b := by
  have hp := mixedPeriod h (by omega) (by omega) hab hc
  have hca := hc.of_dvd_right (dvd_mul_right a b)
  have hcb := hc.of_dvd_right (dvd_mul_left b a)
  have hda := (ordDvd.mpr (totientPeriod hca)).trans (Nat.dvd_lcm_left a.totient b.totient)
  have hdb := (ordDvd.mpr (totientPeriod hcb)).trans (Nat.dvd_lcm_right a.totient b.totient)
  have hd := Nat.le_of_dvd (Nat.lcm_pos
    (Nat.totient_pos.mpr (by omega : 0 < a)) (Nat.totient_pos.mpr (by omega : 0 < b)))
    (Nat.lcm_dvd hda hdb)
  have he := lcmTotientBound ha hb
  zify [show 1 ≤ a by omega,show 1 ≤ b by omega] at hp hd he ⊢
  nlinarith

theorem twiceOddExcluded {c : ℤ} {n b : ℕ} (h : sunPowerLeast c n (2*b))
    (hb : Odd b) (hc : c.natAbs.Coprime b) (ho : c % 2 = 1) : False := by
  have hd : ord c 2 ∣ 1 := ordDvd.mpr (by
    simpa [Int.ModEq] using ho)
  have hab : Nat.Coprime 2 b := by
    rw [Nat.prime_two.coprime_iff_not_dvd]
    obtain ⟨u,hu⟩ := hb
    omega
  exact incomparable h (by decide) hab hc (hd.trans (one_dvd _))


theorem coprimeLeastBound {c : ℤ} {n m : ℕ} (hc : 1 < |c|)
    (h₁ : ¬ c ≡ 3 [ZMOD 8]) (h₂ : ¬ -c ≡ 3 [ZMOD 8])
    (hn : c.natAbs + 1 < n) (h : sunPowerLeast c n m)
    (hu : c.natAbs.Coprime m) (hm : ¬m.Prime) : 4*n ≤ m := by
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
    exact primePowerLeastBound hc h₁ h₂ hn hp hk' h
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
  exact mixedBound h (by omega) hb2 hab hu

end SunTriangular
