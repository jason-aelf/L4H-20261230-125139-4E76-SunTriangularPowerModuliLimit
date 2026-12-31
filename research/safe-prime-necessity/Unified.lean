import Tail
import Finite

namespace SunTriangular

theorem twoSharedSix {c : ℤ} {n m r : ℕ} (hr : 6 ≤ r)
    (hc : (r : ℤ) ∣ c) (hm : r ∣ m) (h : sunPowerMod c n m) :
    6*n ≤ m+6 := by
  obtain ⟨b, rfl⟩ := hm
  have hb : 0 < b := Nat.pos_of_mul_pos_left h.1
  obtain ⟨a, ha⟩ := hc
  let f : Fin (n-1) → ZMod b := fun i =>
    ((a * c^((i.val+2)*(i.val+1)/2-1) : ℤ) : ZMod b)
  have he (i : ℕ) :
      sunPowerValue c (i+2) = (r:ℤ) * (a*c^((i+2)*(i+1)/2-1)) := by
    have hpow : 1 ≤ (i+2)*(i+1)/2 := by
      have := Nat.mul_le_mul (show 2 ≤ i+2 by omega) (show 1 ≤ i+1 by omega)
      omega
    rw [sunPowerValue, show i+2-1=i+1 by omega,
      show c^((i+2)*(i+1)/2) = c^((i+2)*(i+1)/2-1)*c by
        rw [← pow_succ, Nat.sub_add_cancel hpow], ha]
    ring
  have aux (i j : Fin (n-1)) (hij : i < j) (heq : f i = f j) : False := by
    have hb0 : NeZero b := ⟨hb.ne'⟩
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ b).mp heq
    obtain ⟨q,hq⟩ := hd
    apply h.2 (i.val+2) (j.val+2) (by omega) (by exact Nat.add_lt_add_right hij 2)
      (by have := j.isLt; omega)
    rw [Int.modEq_iff_dvd,he,he,Nat.cast_mul]
    refine ⟨q,?_⟩
    linear_combination (r:ℤ)*hq
  have inj : Function.Injective f := by
    intro i j hh
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (aux i j hij hh).elim
    · exact hij
    · exact (aux j i hij hh.symm).elim
  have hb0 : NeZero b := ⟨hb.ne'⟩
  have hcount : n-1 ≤ b := by simpa using Fintype.card_le_of_injective f inj
  have := Nat.mul_le_mul hr hcount
  omega

theorem largePowerSix {c : ℤ} {n p k b : ℕ}
    (hp : (p:ℤ) ∣ c) (hp2 : 2 ≤ p) (hk : 2 ≤ k) (hpk : 8 ≤ p^k)
    (hab : (p^k).Coprime b) (h : sunPowerMod c n (p^k*b)) (hn : 9 ≤ n) :
    6*n ≤ p^k*b+8 := by
  have hb := Nat.pos_of_mul_pos_left h.1
  have hpow : 2^k ≤ p^k := Nat.pow_le_pow_left hp2 k
  have hx (j : ℕ) (hj : 6 ≤ j) : 6*(j+1) ≤ 2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j _ ih => rw [pow_succ]; omega
  by_cases hk6 : 6 ≤ k
  · have hl := (hx k hk6).trans hpow
    by_cases hkn : k < n
    · have ht := tailLength hp hkn hab h
      have hnk : n ≤ (k+1)*(n-k) := by
        have hh := Nat.mul_le_mul_left k (show 1 ≤ n-k by omega)
        rw [mul_one] at hh
        rw [add_mul,one_mul]
        omega
      calc
        6*n ≤ 6*((k+1)*(n-k)) := Nat.mul_le_mul_left _ hnk
        _ = 6*(k+1)*(n-k) := by ring
        _ ≤ p^k*b := Nat.mul_le_mul hl ht
        _ ≤ _ := by omega
    · exact (show 6*n ≤ p^k by omega).trans ((Nat.le_mul_of_pos_right _ hb).trans (by omega))
  · have ht := tailLength hp (by omega) hab h
    interval_cases k <;> norm_num at hpow
    · have := Nat.mul_le_mul hpk ht
      omega
    · have := Nat.mul_le_mul hpk ht
      omega
    · have := Nat.mul_le_mul hpow ht
      omega
    · have := Nat.mul_le_mul hpow ht
      omega

theorem compositeSix {c : ℤ} {n m : ℕ} (hc : 1 < |c|)
    (h₁ : ¬ c ≡ 3 [ZMOD 8]) (h₂ : ¬ -c ≡ 3 [ZMOD 8])
    (hn : c.natAbs + 1 < n) (h : sunPowerLeast c n m) (hm : ¬m.Prime) :
    6*n ≤ m+8 := by
  have hn9 : 9 ≤ n := by
    by_contra! hh
    obtain ⟨q,hq,hp⟩ := prime_through_eight hc h₁ h₂ hn (by omega)
    exact hm ((h.unique hq).symm ▸ hp)
  by_cases hu : c.natAbs.Coprime m
  · have := coprimeSix hc h₁ h₂ hn h hu hm hn9
    omega
  obtain ⟨p,hp,hpc,hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hu
  let k := m.factorization p
  let b := m / p^k
  have eq : p^k*b = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hk := hp.factorization_pos_of_dvd h.1.1.ne' hpm
  have hab : (p^k).Coprime b := (hp.coprime_pow_of_not_dvd
    (Nat.not_dvd_ordCompl hp h.1.1.ne')).symm
  have hp2 := hp.two_le
  by_cases hb : c.natAbs.Coprime b
  · rw [← eq] at h ⊢
    by_cases hk1 : k = 1
    · rw [hk1,pow_one] at hab h ⊢
      exact sharedUnitSix (Int.natCast_dvd.mpr hpc) hp2 hab h hn9 hb
    by_cases hpk : 8 ≤ p^k
    · exact largePowerSix (Int.natCast_dvd.mpr hpc) hp2 (by omega) hpk hab h.1 hn9
    have hk2 : k = 2 := by
      by_contra! hh
      have hx : 2^3 ≤ p^k := (Nat.pow_le_pow_left hp2 3).trans
        (Nat.pow_le_pow_right hp.pos (by omega))
      norm_num at hx
      omega
    have he : p = 2 := by
      by_contra! hh
      have hx : 3^2 ≤ p^k := by rw [hk2]; exact Nat.pow_le_pow_left (by omega) _
      norm_num at hx
      omega
    subst p
    rw [hk2] at hab h ⊢
    have := sharedFourSix (Int.natCast_dvd.mpr hpc) hab h hn9 hb
    omega
  · obtain ⟨q,hq,hqc,hqb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hb
    have hne : q ≠ p := by
      rintro rfl
      exact Nat.not_dvd_ordCompl hp h.1.1.ne' hqb
    have hq2 := hq.two_le
    have h6 : 6 ≤ p*q := by
      rcases lt_or_gt_of_ne hne with hl|hl
      · exact Nat.mul_le_mul (show 3 ≤ p by omega) hq2
      · exact Nat.mul_le_mul hp2 (show 3 ≤ q by omega)
    have hr : p*q ∣ m := by
      rw [← eq]
      exact Nat.mul_dvd_mul (dvd_pow_self _ hk.ne') hqb
    have hd : p*q ∣ c.natAbs := (hp.coprime_iff_not_dvd.mpr
      (fun he => hne ((Nat.dvd_prime hq).mp he |>.resolve_left hp.ne_one |>.symm))).mul_dvd_of_dvd_of_dvd hpc hqc
    have := twoSharedSix h6 (Int.natCast_dvd.mpr hd) hr h.1
    omega

theorem primeOfSafePrime {c : ℤ} {n m p q : ℕ} (hc : 1 < |c|)
    (h₁ : ¬ c ≡ 3 [ZMOD 8]) (h₂ : ¬ -c ≡ 3 [ZMOD 8])
    (hn : c.natAbs+1 < n) (h : sunPowerLeast c n m)
    (hp : p.Prime) (hq : q.Prime) (he : p = 2*q+1)
    (hl : 2*n ≤ q+1) (hh : p+8 < 6*n) : m.Prime := by
  by_contra hm
  have := compositeSix hc h₁ h₂ hn h hm
  have := h.2 (safePrimeSeparator hp hq he hl hc hn)
  omega

theorem primeThroughTwentySeven {c : ℤ} (hc : 1 < |c|)
    (h₁ : ¬ c ≡ 3 [ZMOD 8]) (h₂ : ¬ -c ≡ 3 [ZMOD 8])
    {n : ℕ} (hn : c.natAbs + 1 < n) (hmax : n ≤ 27) :
    ∃ m, sunPowerLeast c n m ∧ m.Prime := by
  by_cases hmin : n ≤ 16
  · exact primeThroughSixteen hc h₁ h₂ hn hmin
  have ha : 1 < c.natAbs := by
    exact_mod_cast (show (1:ℤ) < (c.natAbs:ℤ) by simpa using hc)
  obtain ⟨m,hm⟩ := least_exists ha n
  refine ⟨m,hm,?_⟩
  by_cases hl : n ≤ 21
  · exact primeOfSafePrime hc h₁ h₂ hn hm (p := 83) (q := 41)
      (by decide) (by decide) rfl (by omega) (by omega)
  · exact primeOfSafePrime hc h₁ h₂ hn hm (p := 107) (q := 53)
      (by decide) (by decide) rfl (by omega) (by omega)

end SunTriangular
