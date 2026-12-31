import Spacing

namespace SunTriangular

theorem dyadicOrderSeparator {c : ℤ} {n b k : ℕ} (hb : 0 < b)
    (hc : c.natAbs.Coprime b) (he : 2^k ∣ ord c b) (hn : n ≤ 2^k) :
    sunPowerMod c n b := by
    refine ⟨hb, ?_⟩
    intro i j hi hij hj h
    have hxy : i*(i-1)/2 ≤ j*(j-1)/2 := by gcongr
    have hd := he.trans (ordEq hxy hc h)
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

def exceptionalAt (c : ℤ) (k : ℕ) : Prop :=
  ∃ u : ℕ, (u = 1 ∨ u = 3) ∧ (u*2^k+1).Prime ∧
    ¬ c^((u*2^k+1)/2) ≡ 1 [ZMOD ((u*2^k+1:ℕ):ℤ)]

theorem exceptionalSeparates {c : ℤ} {k u : ℕ} (hp : (u*2^k+1).Prime)
    (hnp : ¬ c^((u*2^k+1)/2) ≡ 1 [ZMOD ((u*2^k+1:ℕ):ℤ)])
    (hc : c.natAbs.Coprime (u*2^k+1)) :
    sunPowerMod c (2^k) (u*2^k+1) := by
  apply dyadicOrderSeparator hp.pos hc _ le_rfl
  have hd := ordDvd.mpr (totientPeriod hc)
  rw [Nat.totient_prime hp,Nat.add_sub_cancel] at hd
  let d := ord c (u*2^k+1)
  change d ∣ u*2^k at hd
  have hpos := ordPos hc hp.pos
  obtain ⟨j,v,hv,he⟩ := Nat.exists_eq_two_pow_mul_odd hpos.ne'
  change d = 2^j*v at he
  change 2^k ∣ d
  rw [he]
  by_contra hnd
  have hj : j < k := by
    by_contra! hkj
    exact hnd ((pow_dvd_pow 2 hkj).trans (dvd_mul_right _ _))
  obtain ⟨t,ht⟩ := hd
  have ht' : 2 ∣ t := by
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ k by omega)
    rw [hl,pow_add,pow_succ,he] at ht
    have e : (2^j)*(u*2*2^l) = (2^j)*(v*t) := by linear_combination ht
    have ee := mul_left_cancel₀ (show (2:ℕ)^j ≠ 0 by positivity) e
    have hd2 : 2 ∣ v*t := ⟨u*2^l,by rw [← ee]; ring⟩
    exact (Nat.prime_two.dvd_mul.mp hd2).resolve_left (by rw [Nat.odd_iff] at hv; omega)
  obtain ⟨w,hw⟩ := ht'
  rw [hw] at ht
  apply hnp (ordDvd.mp ⟨w,by change (u*2^k+1)/2 = d*w; rw [show d*(2*w)=2*(d*w) by ring] at ht; omega⟩)

open Filter Topology

theorem exceptionsBounded {c : ℤ} (a : ℕ → ℕ)
    (ha : ∀ n, 0 < n → sunPowerLeast c n (a n))
    (ht : Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop (𝓝 4)) :
    ∀ᶠ k : ℕ in atTop, ¬ exceptionalAt c k := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (ht.eventually (lt_mem_nhds (show (7:ℝ)/2 < 4 by norm_num)))
  filter_upwards [eventually_ge_atTop (max N (max c.natAbs 2))] with k hk
  rintro ⟨u,hu,hp,hnp⟩
  have hpow : k < 2^k := Nat.lt_two_pow_self
  have hc : c.natAbs.Coprime (u*2^k+1) := by
    apply (hp.coprime_iff_not_dvd.mpr _).symm
    intro hd
    have hca : 0 < c.natAbs := by
      by_contra! hzero
      have hz : c = 0 := by omega
      subst c
      have hsep := (ha 3 (by decide)).1
      exact hsep.2 2 3 (by decide) (by decide) (by decide) (by simp [sunPowerValue])
    have := Nat.le_of_dvd hca hd
    rcases hu with rfl|rfl <;> omega
  have hle := (ha (2^k) (by positivity)).2 (exceptionalSeparates hp hnp hc)
  have hl := (lt_div_iff₀ (by positivity : 0 < ((2^k:ℕ):ℝ))).mp (hN (2^k) (by omega))
  have hle' : (a (2^k):ℝ) ≤ (u:ℝ)*2^k+1 := by exact_mod_cast hle
  have hx : (3:ℝ) ≤ 2^k := by exact_mod_cast (show 3 ≤ 2^k by omega)
  push_cast at hl
  rcases hu with rfl|rfl <;> norm_num at hle' <;> linarith

theorem fullLimitExcludesExceptions (h : wishpool_target_prop) (c : ℤ) (hc : 1 < |c|) :
    ∀ᶠ k : ℕ in atTop, ¬ exceptionalAt c k := by
  obtain ⟨a,ha,ht⟩ := h c hc
  exact exceptionsBounded a ha ht

def quarterException (c : ℤ) (k : ℕ) : Prop :=
  (2^k+1 : ℕ).Prime ∧ ¬ c^((2^k+1)/4) ≡ 1 [ZMOD ((2^k+1:ℕ):ℤ)]

theorem quarterSeparates {c : ℤ} {k : ℕ} (hk : 2 ≤ k)
    (he : quarterException c k) (hc : c.natAbs.Coprime (2^k+1)) :
    sunPowerMod c (2^(k-1)) (2^k+1) := by
  obtain ⟨hp,hn⟩ := he
  have hd := ordDvd.mpr (totientPeriod hc)
  rw [Nat.totient_prime hp,Nat.add_sub_cancel] at hd
  obtain ⟨j,hjk,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hle : k-1 ≤ j := by
    by_contra! hj
    apply hn
    apply ordDvd.mp
    rw [he,show (2^k+1)/4 = 2^(k-2) by
      obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hk
      rw [add_comm 2 t] at ht
      rw [ht,pow_add,Nat.add_sub_cancel]
      norm_num
      omega]
    exact pow_dvd_pow _ (by omega)
  exact dyadicOrderSeparator hp.pos hc (he.symm ▸ pow_dvd_pow _ hle) le_rfl

theorem quarterExceptionsBounded {c : ℤ} (hc : 1 < |c|) (a : ℕ → ℕ)
    (ha : ∀ n, 0 < n → sunPowerLeast c n (a n))
    (ht : Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop (𝓝 4)) :
    ∀ᶠ k : ℕ in atTop, ¬ quarterException c k := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (ht.eventually (lt_mem_nhds (show (3:ℝ) < 4 by norm_num)))
  filter_upwards [eventually_ge_atTop (max (N+1) (max c.natAbs 2))] with k hk he
  have hpow : k < 2^k := Nat.lt_two_pow_self
  have hpow' : k-1 < 2^(k-1) := Nat.lt_two_pow_self
  have hu : c.natAbs.Coprime (2^k+1) := by
    apply (he.1.coprime_iff_not_dvd.mpr _).symm
    intro hd
    have hpos : 0 < c.natAbs := Int.natAbs_pos.mpr (by intro e; simp [e] at hc)
    have := Nat.le_of_dvd hpos hd
    omega
  have he' := quarterSeparates (by omega) he hu
  have hle := (ha _ (by positivity)).2 he'
  have hl := (lt_div_iff₀ (by positivity : 0 < ((2^(k-1):ℕ):ℝ))).mp
    (hN (2^(k-1)) (by omega))
  have hle' : (a (2^(k-1)):ℝ) ≤ (2:ℝ)^k+1 := by exact_mod_cast hle
  have hp' : (2:ℝ)^k = 2^(k-1)*2 := by
    conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ]
  have hx : (2:ℝ) ≤ 2^(k-1) := by exact_mod_cast (show 2 ≤ 2^(k-1) by omega)
  push_cast at hl
  linarith

theorem generalLower {c : ℤ} (hc : 1 < |c|)
    (h₁ : ¬ c ≡ 3 [ZMOD 8]) (h₂ : ¬ -c ≡ 3 [ZMOD 8])
    {K n p : ℕ} (he : ∀ k ≥ K, ¬ exceptionalAt c k)
    (hf : ∀ k ≥ K, ¬ quarterException c k) (hn : 100 ≤ n) (hnc : c.natAbs+1 < n) (hnK : 3*2^K+1 < n)
    (h : sunPowerLeast c n p) : 4*n ≤ p+7 := by
  by_cases hi : 2*p < 9*n
  · have hp : p.Prime := by
      by_contra hnp
      have := compositeSix hc h₁ h₂ hnc h hnp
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

theorem spacingWithFiniteExceptions {c : ℤ} (a : ℕ → ℕ) (hc : 1 < |c|)
    (h₁ : ¬ c ≡ 3 [ZMOD 8]) (h₂ : ¬ -c ≡ 3 [ZMOD 8])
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
    have hl := generalLower hc h₁ h₂ (fun k hk => (hK k hk).1) (fun k hk => (hK k hk).2) h100 hnc hnK (ha n (by omega))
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

theorem restrictedLimitCharacterization :
    (∀ c : ℤ, 1 < |c| → (¬ c ≡ 3 [ZMOD 8]) → (¬ -c ≡ 3 [ZMOD 8]) →
      ∃ a : ℕ → ℕ, (∀ n, 0 < n → sunPowerLeast c n (a n)) ∧
        Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop (𝓝 4)) ↔
    safeSpacing ∧ (∀ c : ℤ, 1 < |c| → (¬ c ≡ 3 [ZMOD 8]) → (¬ -c ≡ 3 [ZMOD 8]) →
      ∀ᶠ k : ℕ in atTop, ¬ exceptionalAt c k ∧ ¬ quarterException c k) := by
  constructor
  · intro h
    refine ⟨baseTwoEquivalence.mp (h 2 (by decide) (by decide) (by decide)),?_⟩
    intro c hc h₁ h₂
    obtain ⟨a,ha,ht⟩ := h c hc h₁ h₂
    exact (exceptionsBounded a ha ht).and (quarterExceptionsBounded hc a ha ht)
  · rintro ⟨hs,he⟩ c hc h₁ h₂
    have hn : 1 < c.natAbs := by
      exact_mod_cast (show (1:ℤ) < (c.natAbs:ℤ) by simpa using hc)
    choose a ha using fun n => least_exists hn n
    exact ⟨a,fun n _ => ha n,spacingWithFiniteExceptions a hc h₁ h₂
      (fun n _ => ha n) hs (he c hc h₁ h₂)⟩

theorem quarterAtSeventeen : quarterException 2 4 ∧ ¬ exceptionalAt 2 4 := by
  refine ⟨⟨by norm_num, by decide⟩,?_⟩
  rintro ⟨u,hu,hp,hn⟩
  rcases hu with rfl|rfl
  · exact hn (by decide)
  · exact (show ¬ Nat.Prime (3*2^4+1) by decide) hp

end SunTriangular
