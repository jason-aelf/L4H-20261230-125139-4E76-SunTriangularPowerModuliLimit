import Exceptions

namespace SunTriangular

theorem coprimeSixOrDyadic {c : ℤ} {n m : ℕ} (h : sunPowerLeast c n m)
    (hu : c.natAbs.Coprime m) (hm : ¬m.Prime) (hn9 : 9 ≤ n) (hndy : ¬ ∃ k : ℕ, m = 2^k) : 6*n ≤ m+6 := by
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
    · exact (hndy ⟨k, by simpa [hp2] using he.symm⟩).elim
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

theorem compositeSixOrDyadic {c : ℤ} {n m : ℕ} (h : sunPowerLeast c n m)
    (hm : ¬m.Prime) (hn9 : 9 ≤ n) (hndy : ¬ ∃ k : ℕ, m = 2^k) : 6*n ≤ m+8 := by
  by_cases hu : c.natAbs.Coprime m
  · have := coprimeSixOrDyadic h hu hm hn9 hndy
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

theorem oddLiftEight {c : ℤ} (h : c^2 ≡ 1 [ZMOD 8]) (k : ℕ) :
    c^(2^(k+1)) ≡ 1 [ZMOD (2^(k+3):ℤ)] := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [pow_succ 2 (k+1), pow_mul]
    rw [Int.modEq_iff_dvd] at ih ⊢
    obtain ⟨z,hz⟩ := ih
    rw [show k+1+3 = k+3+1 by omega, pow_succ]
    refine ⟨z - 2^(k+2)*z^2, ?_⟩
    have e : c^(2^(k+1)) = 1 - 2^(k+3)*z := by linarith
    rw [e, show 2^(k+3) = (2:ℤ)^(k+2)*2 by exact pow_succ _ _]
    ring

theorem oddPowerFour {c : ℤ} {n k : ℕ} (hn : 4 ≤ n)
    (ho : c % 2 = 1)
    (h : sunPowerMod c n (2^k)) : 4*n ≤ 2^k := by
  have hbase : c^2 ≡ 1 [ZMOD 8] := by
    unfold Int.ModEq
    have he : c = 2*(c/2)+1 := by omega
    rw [he]
    have hdiv : 2 ∣ (c/2)*(c/2+1) := by
      apply Int.prime_two.dvd_mul.mpr
      omega
    obtain ⟨x,hx⟩ := hdiv
    have hq : (2*(c/2)+1)^2 = 8*x+1 := by nlinarith
    rw [hq]
    omega
  by_cases hk : k < 3
  · exfalso
    apply adjacentCollision h (d := 2) (by omega) (by omega)
    push_cast
    exact hbase.of_dvd (pow_dvd_pow (2:ℤ) (show k ≤ 3 by omega))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ k by omega)
  rw [add_comm 3 j] at h ⊢
  have hi : n ≤ 2^(j+1) := by
    by_contra! he
    apply adjacentCollision h (d := 2^(j+1)) (by exact Nat.one_le_pow _ _ (by decide)) he
    push_cast
    exact oddLiftEight hbase j
  rw [show 2^(j+3) = 4 * 2^(j+1) by ring]
  exact Nat.mul_le_mul_left _ hi

open Filter Topology

theorem allBasesLower {c : ℤ} (hc : 1 < |c|)
    {K n p : ℕ} (he : ∀ k ≥ K, ¬ exceptionalAt c k)
    (hf : ∀ k ≥ K, ¬ quarterException c k) (hn : 100 ≤ n) (hnc : c.natAbs+1 < n) (hnK : 3*2^K+1 < n)
    (h : sunPowerLeast c n p) : 4*n ≤ p+7 := by
  by_cases hdy : ∃ k : ℕ, p = 2^k
  · obtain ⟨k,rfl⟩ := hdy
    by_cases he : 2 ∣ c
    · have := divisorPowerBound (by omega) (by decide : 2 ≤ 2) (by simpa using he) h.1
      omega
    · have := oddPowerFour (by omega) (by omega) h.1
      omega
  by_cases hi : 2*p < 9*n
  · have hp : p.Prime := by
      by_contra hnp
      have := compositeSixOrDyadic h hnp (by omega) hdy
      omega
    have hl := length_le_modulus h.1
    have hpos : 0 < c.natAbs := Int.natAbs_pos.mpr (by intro e; simp [e] at hc)
    have hu : c.natAbs.Coprime p := by
      apply (hp.coprime_iff_not_dvd.mpr _).symm
      intro hd
      have := Nat.le_of_dvd hpos hd
      omega
    have aux (u k : ℕ) (hu : u = 1 ∨ u = 3) (eq : p = u*2^k+1) : 4*n ≤ p+7 := by
      have hkK : K ≤ k := by
        by_contra! hk
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ K by omega)
        rcases hu with rfl|rfl <;> omega
      have hper : c^((u*2^k+1)/2) ≡ 1 [ZMOD ((u*2^k+1:ℕ):ℤ)] := by
        by_contra hn'
        exact he k hkK ⟨u,hu,eq ▸ hp,hn'⟩
      have hk : 0 < k := by
        by_contra! hn'
        rw [show k = 0 by omega,pow_zero,mul_one] at eq
        omega
      rcases hu with rfl|rfl
      · simp only [one_mul] at eq
        have hk2 : 2 ≤ k := by
          by_contra! ht
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 1 by omega)
          norm_num at this
          omega
        have hper' : c^((2^k+1)/4) ≡ 1 [ZMOD ((2^k+1:ℕ):ℤ)] := by
          by_contra ht
          exact hf k hkK ⟨eq ▸ hp,ht⟩
        obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hk2
        rw [add_comm 2 j] at hj
        rw [hj,pow_add] at eq hper'
        norm_num at eq hper'
        rw [show (2^j*4+1)/4 = 2^j by omega] at hper'
        have eqZ : (p:ℤ) = 2^j*4+1 := by exact_mod_cast eq
        rw [← eqZ] at hper'
        have hn' : n ≤ 2^j := by
          by_contra! ht
          exact adjacentCollision h.1 (Nat.one_le_pow _ _ (by decide)) ht hper'
        omega
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [pow_succ] at eq hper
      have hx : (3*(2^j*2)+1)/2 = 3*2^j := by
        omega
      rw [hx,← eq] at hper
      have := factorBound h.1 (by decide : Odd 3) (by positivity) hper
      omega
    rcases nearPrime hp hu h.1 hn hi with ⟨k,eq⟩|⟨k,eq⟩|⟨q,hq,eq⟩
    · exact aux 1 k (Or.inl rfl) (by simpa using eq)
    · exact aux 3 k (Or.inr rfl) eq
    · have hper := totientPeriod hu
      rw [Nat.totient_prime hp,show p-1 = q*2 by omega] at hper
      have hqo := hq.odd_of_ne_two (by omega)
      have := factorBound h.1 hqo (by decide : 0 < 2) hper
      omega
  · omega

theorem allBasesLimit {c : ℤ} (a : ℕ → ℕ) (hc : 1 < |c|)
    (ha : ∀ n, 0 < n → sunPowerLeast c n (a n)) (hs : safeSpacing)
    (he : ∀ᶠ k : ℕ in atTop, ¬ exceptionalAt c k ∧ ¬ quarterException c k) :
    Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop (𝓝 4) := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 he
  let N := max 100 (max (c.natAbs+2) (3*2^K+2))
  have hmax : ∀ n ≥ N, 100 ≤ n ∧ c.natAbs+1 < n ∧ 3*2^K+1 < n := by
    intro n hn
    unfold N at hn
    omega
  apply tendsto_order.2
  constructor
  · intro b hb
    have hsmall := (tendsto_const_div_atTop_nhds_zero_nat (7:ℝ)).eventually
      (gt_mem_nhds (show 0 < 4-b by linarith))
    filter_upwards [eventually_ge_atTop N,hsmall] with n hn hx
    obtain ⟨h100,hnc,hnK⟩ := hmax n hn
    have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hg := (div_lt_iff₀ hpos).mp hx
    have hl := allBasesLower hc (fun k hk => (hK k hk).1) (fun k hk => (hK k hk).2) h100 hnc hnK (ha n (by omega))
    have hl' : 4*(n:ℝ) ≤ a n + 7 := by exact_mod_cast hl
    exact (lt_div_iff₀ hpos).mpr (by linarith)
  · intro b hb
    filter_upwards [eventually_ge_atTop N,hs b hb] with n hn hq
    obtain ⟨h100,hnc,_⟩ := hmax n hn
    obtain ⟨q,hq,hp,hl,hu⟩ := hq
    have hm := ha n (by omega)
    have hle := hm.2 (safePrimeSeparator hp hq rfl (by omega) hc hnc)
    have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact (div_lt_iff₀ hpos).mpr ((Nat.cast_le.mpr hle).trans_lt hu)

theorem fullCharacterization :
    wishpool_target_prop ↔
    safeSpacing ∧ (∀ c : ℤ, 1 < |c| →
      ∀ᶠ k : ℕ in atTop, ¬ exceptionalAt c k ∧ ¬ quarterException c k) := by
  constructor
  · intro h
    refine ⟨fullLimitRequiresSpacing h,?_⟩
    intro c hc
    obtain ⟨a,ha,ht⟩ := h c hc
    exact (exceptionsBounded a ha ht).and (quarterExceptionsBounded hc a ha ht)
  · rintro ⟨hs,he⟩ c hc
    have hn : 1 < c.natAbs := by
      exact_mod_cast (show (1:ℤ) < (c.natAbs:ℤ) by simpa using hc)
    choose a ha using fun n => least_exists hn n
    exact ⟨a,fun n _ => ha n,allBasesLimit a hc (fun n _ => ha n) hs (he c hc)⟩

theorem sharpPowerFour : sunPowerMod 3 8 32 ∧ 4*8 = 32 := by
  exact ⟨(separates_iff 3 8 32).mp (by decide),rfl⟩

end SunTriangular
