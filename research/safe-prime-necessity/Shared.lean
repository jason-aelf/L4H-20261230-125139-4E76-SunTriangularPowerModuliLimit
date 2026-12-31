import Mixed

namespace SunTriangular

theorem tailZero {c : ℤ} {p k i : ℕ} (hp : (p:ℤ) ∣ c) (hi : k+1 ≤ i) :
    sunPowerValue c i ≡ 0 [ZMOD ((p^k:ℕ):ℤ)] := by
  rw [sunPowerValue, Int.modEq_zero_iff_dvd]
  push_cast
  have h : k ≤ i*(i-1)/2 := by
    by_cases hk : k = 0
    · simp [hk]
    · have h : 2*k ≤ i*(i-1) := Nat.mul_le_mul (by omega) (by omega)
      omega
  exact (pow_dvd_pow (p:ℤ) h).trans (pow_dvd_pow_of_dvd hp _)

theorem tailCount {c : ℤ} {r k b n : ℕ} (hz : ∀ i, k+1 ≤ i → sunPowerValue c i ≡ 0 [ZMOD (r:ℤ)]) (hab : r.Coprime b)
    (h : sunPowerMod c n (r*b)) : n-k ≤ b := by
  have hb : 0 < b := Nat.pos_of_mul_pos_left h.1
  let f : Fin (n-k) → Fin b := fun i =>
    ⟨(sunPowerValue c (k+1+i.val) % (b:ℤ)).toNat, by
      have hbp : (0:ℤ) < b := by exact_mod_cast hb
      have h₁ := Int.emod_nonneg (sunPowerValue c (k+1+i.val)) hbp.ne'
      have h₂ := Int.emod_lt_of_pos (sunPowerValue c (k+1+i.val)) hbp
      omega⟩
  have inj : Function.Injective f := by
    have aux (i j : Fin (n-k)) (hij : i < j) (he : f i = f j) : False := by
      have he' : sunPowerValue c (k+1+i.val) ≡ sunPowerValue c (k+1+j.val) [ZMOD (b:ℤ)] := by
        have hbp : (0:ℤ) < b := by exact_mod_cast hb
        have e := congrArg Fin.val he
        change (sunPowerValue c (k+1+i.val) % (b:ℤ)).toNat =
          (sunPowerValue c (k+1+j.val) % (b:ℤ)).toNat at e
        unfold Int.ModEq
        have h₁ := Int.emod_nonneg (sunPowerValue c (k+1+i.val)) hbp.ne'
        have h₂ := Int.emod_nonneg (sunPowerValue c (k+1+j.val)) hbp.ne'
        omega
      apply h.2 (k+1+i.val) (k+1+j.val) (by omega) (by omega) (by omega)
      rw [Nat.cast_mul]
      have hzero := (hz _ (show k+1 ≤ k+1+i.val by omega)).trans
        (hz _ (show k+1 ≤ k+1+j.val by omega)).symm
      exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hab)).mp ⟨hzero,he'⟩
    intro i j he
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (aux i j hij he).elim
    · exact hij
    · exact (aux j i hij he.symm).elim
  simpa using Fintype.card_le_of_injective f inj

theorem tailLength {c : ℤ} {p k b n : ℕ} (hp : (p:ℤ) ∣ c) (_hk : k < n) (hab : (p^k).Coprime b)
    (h : sunPowerMod c n (p^k*b)) : n-k ≤ b :=
  tailCount (fun _ hi => tailZero hp hi) hab h

theorem largeSharedBound {c : ℤ} {p k b n : ℕ} (hp : (p:ℤ) ∣ c)
    (hp' : 2 ≤ p) (hk : 0 < k) (hn : 9 ≤ n) (hpk : 5 ≤ p^k)
    (hab : (p^k).Coprime b) (h : sunPowerMod c n (p^k*b)) : 4*n ≤ p^k*b := by
  have hb : 0 < b := Nat.pos_of_mul_pos_left h.1
  have hpow : 2^k ≤ p^k := Nat.pow_le_pow_left hp' k
  have hlarge (j : ℕ) (hj : 5 ≤ j) : 4*(j+1) ≤ 2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j _ ih => rw [pow_succ]; omega
  by_cases hkn : k < n
  · have ht := tailLength hp hkn hab h
    by_cases hsmall : k < 5
    · have h₁ : 4*n ≤ p^k*(n-k) := by
        have h₃ := Nat.mul_le_mul_right (n-k) hpk
        have h₄ := Nat.mul_le_mul_right (n-k) hpow
        have h₅ : k = 2 → 9 ≤ p^k := by
          intro he
          subst k
          have hp₃ : 3 ≤ p := by
            by_contra! he
            have : p = 2 := by omega
            norm_num [this] at hpk
          exact Nat.pow_le_pow_left hp₃ 2
        interval_cases k <;> norm_num at h₃ h₄ ⊢
        · omega
        · have he := Nat.mul_le_mul_right (n-2) (h₅ rfl)
          omega
        · omega
        · omega
      exact h₁.trans (Nat.mul_le_mul_left _ ht)
    · have h₁ : n ≤ (k+1)*(n-k) := by
        have h₂ := Nat.mul_le_mul_left k (show 1 ≤ n-k by omega)
        rw [mul_one] at h₂
        rw [add_mul,one_mul]
        omega
      calc
        _ ≤ 4*((k+1)*(n-k)) := Nat.mul_le_mul_left _ h₁
        _ = 4*(k+1)*(n-k) := by ring
        _ ≤ _ := Nat.mul_le_mul (((hlarge k (by omega)).trans hpow)) ht
  · have h₁ := (hlarge k (by omega)).trans hpow
    exact (show 4*n ≤ p^k by omega).trans (Nat.le_mul_of_pos_right _ hb)

theorem sharedPeriod {c : ℤ} {p k b n d : ℕ} (hp : (p:ℤ) ∣ c)
    (hab : (p^k).Coprime b) (h : sunPowerMod c n (p^k*b))
    (he : c^d ≡ 1 [ZMOD (b:ℤ)]) (hd : 0 < d) :
    n ≤ d ∨ d ≤ k := by
  by_contra! h'
  have eq : (d+1)*((d+1)-1)/2 = d*(d-1)/2 + d := by
    have hx : (d+1)*d = d*(d-1) + 2*d := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
      ring
    rw [Nat.add_sub_cancel, hx, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  apply h.2 d (d+1) (by omega) (by omega) (by omega)
  rw [Nat.cast_mul]
  apply (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hab)).mp
  refine ⟨(tailZero hp (by omega : k+1 ≤ d)).trans
    (tailZero hp (by omega : k+1 ≤ d+1)).symm, ?_⟩
  rw [sunPowerValue,sunPowerValue,eq,pow_add]
  simpa using (he.mul_left (c^(d*(d-1)/2))).symm

theorem sharedFour {c : ℤ} {b n : ℕ} (hp : 2 ∣ c)
    (hab : (2^2).Coprime b) (h : sunPowerMod c n (2^2*b))
    (hc : c.natAbs.Coprime b) (hn : 9 ≤ n) : 4*n ≤ 2^2*b := by
  have hb : 0 < b := Nat.pos_of_mul_pos_left h.1
  have hd := Nat.totient_pos.mpr hb
  have he := totientPeriod hc
  have hsep := sharedPeriod (p := 2) (by simpa using hp) hab h he hd
  have hb' := tailLength (p := 2) (by simpa using hp) (by omega) hab h
  have ht := Nat.totient_lt b (by omega)
  rcases hsep with h₁|h₁
  · norm_num
    omega
  · have e : c^(3*b.totient) ≡ 1 [ZMOD (b:ℤ)] := by
      rw [mul_comm,pow_mul]
      simpa using he.pow 3
    have := sharedPeriod (p := 2) (by simpa using hp) hab h e (by omega)
    omega

theorem smallShared {c : ℤ} {n m p : ℕ} (hn : 9 ≤ n)
    (h : sunPowerMod c n m) (hm : m < 4*n) (hp : p.Prime)
    (hd : p ∣ c.natAbs) (hdm : p ∣ m) :
    (p = 2 ∧ m.factorization p ≤ 2) ∨ (p = 3 ∧ m.factorization p = 1) := by
  have hm0 := h.1.ne'
  let k := m.factorization p
  let b := m / p^k
  have hk := hp.factorization_pos_of_dvd hm0 hdm
  have he : p^k*b = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hab : (p^k).Coprime b := (hp.coprime_pow_of_not_dvd (Nat.not_dvd_ordCompl hp hm0)).symm
  have hpk : p^k < 5 := by
    by_contra! hpk
    rw [← he] at h hm
    exact (not_le_of_gt hm) (largeSharedBound (Int.natCast_dvd.mpr hd) hp.two_le hk hn hpk hab h)
  have hp' : p ≤ p^k := by simpa using Nat.pow_le_pow_right hp.pos hk
  have h2 := Nat.pow_le_pow_left hp.two_le k
  have hk' : k ≤ 2 := by
    by_contra! hlt
    have h₃ : 2^3 ≤ 2^k := Nat.pow_le_pow_right (by decide) hlt
    norm_num at h₃
    omega
  have hp2 := hp.two_le
  have ho : p = 2 ∨ p = 3 := by
    by_cases he : p = 2
    · exact Or.inl he
    · obtain ⟨a,ha⟩ := hp.odd_of_ne_two he
      omega
  rcases ho with rfl|rfl
  · exact Or.inl ⟨rfl,hk'⟩
  · right
    refine ⟨rfl,?_⟩
    change k = 1
    by_contra! hne
    have h₃ : 3^2 ≤ 3^k := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at h₃
    omega

theorem smallComposite {c : ℤ} {n m : ℕ} (hc : 1 < |c|)
    (h₁ : ¬ c ≡ 3 [ZMOD 8]) (h₂ : ¬ -c ≡ 3 [ZMOD 8])
    (hn : c.natAbs + 1 < n) (h : sunPowerLeast c n m)
    (hm : m < 4*n) (hcomp : ¬m.Prime) :
    (2 ∣ c.natAbs ∧ 2 ∣ m) ∨ (3 ∣ c.natAbs ∧ 3 ∣ m) := by
  have hn' : 9 ≤ n := by
    by_contra! he
    obtain ⟨q,hq,hp⟩ := prime_through_eight hc h₁ h₂ hn (by omega)
    rw [← h.unique hq] at hp
    exact hcomp hp
  have hnc : ¬ c.natAbs.Coprime m := fun hu =>
    (not_le_of_gt hm) (coprimeLeastBound hc h₁ h₂ hn h hu hcomp)
  obtain ⟨p,hp,ha,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  rcases smallShared hn' h.1 hm hp ha hb with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩

end SunTriangular
