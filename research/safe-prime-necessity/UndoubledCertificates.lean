import UndoubledExistence

namespace SunTriangular

def separates (c : ℤ) (n m : ℕ) : Prop :=
  0 < m ∧ ∀ i j : Fin n, i.val < j.val →
    ¬ sunPowerValue c (i.val + 1) ≡ sunPowerValue c (j.val + 1) [ZMOD (m : ℤ)]

instance (c : ℤ) (n m : ℕ) : Decidable (separates c n m) := by
  unfold separates
  infer_instance

theorem separates_iff (c : ℤ) (n m : ℕ) : separates c n m ↔ sunPowerMod c n m := by
  constructor
  · rintro ⟨hm, h⟩
    refine ⟨hm, fun i j hi hij hj => ?_⟩
    have he := h ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩ (by dsimp; omega)
    rwa [show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega] at he
  · rintro ⟨hm, h⟩
    exact ⟨hm, fun i j hij => h _ _ (by omega) (by omega) (by omega)⟩

theorem least_of_certificate {c : ℤ} {n m : ℕ} (hm : separates c n m)
    (hsmall : ∀ d : Fin m, ¬ separates c n d.val) : sunPowerLeast c n m := by
  refine ⟨(separates_iff c n m).mp hm, fun d hd => ?_⟩
  by_contra! hlt
  exact hsmall ⟨d,hlt⟩ ((separates_iff c n d).mpr hd)

theorem sun_examples :
    sunPowerLeast 2 1 1 ∧ sunPowerLeast 2 2 2 ∧ sunPowerLeast 2 3 4 ∧
    sunPowerLeast 2 4 5 ∧ sunPowerLeast 2 5 13 ∧ sunPowerLeast 2 6 17 ∧
    sunPowerLeast 2 7 17 ∧ sunPowerLeast 2 8 17 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply least_of_certificate
    · decide
    · decide

theorem prime_through_eight {c : ℤ} (hc : 1 < |c|)
    (h₁ : ¬ (c ≡ 3 [ZMOD 8])) (h₂ : ¬ (-c ≡ 3 [ZMOD 8]))
    {n : ℕ} (hn : c.natAbs + 1 < n) (hmax : n ≤ 8) :
    ∃ m, sunPowerLeast c n m ∧ m.Prime := by
  have hbound : c.natAbs ≤ 6 := by omega
  have hlo : -6 ≤ c := by omega
  have hhi : c ≤ 6 := by omega
  interval_cases c <;> norm_num [Int.ModEq] at *
  all_goals interval_cases n
  all_goals
    first
    | exact ⟨17, @least_of_certificate (-6) 8 17 (by decide) (by decide), by decide⟩
    | exact ⟨19, @least_of_certificate (-4) 6 19 (by decide) (by decide), by decide⟩
    | exact ⟨23, @least_of_certificate (-4) 7 23 (by decide) (by decide), by decide⟩
    | exact ⟨47, @least_of_certificate (-4) 8 47 (by decide) (by decide), by decide⟩
    | exact ⟨5, @least_of_certificate (-2) 4 5 (by decide) (by decide), by decide⟩
    | exact ⟨13, @least_of_certificate (-2) 5 13 (by decide) (by decide), by decide⟩
    | exact ⟨17, @least_of_certificate (-2) 6 17 (by decide) (by decide), by decide⟩
    | exact ⟨17, @least_of_certificate (-2) 7 17 (by decide) (by decide), by decide⟩
    | exact ⟨17, @least_of_certificate (-2) 8 17 (by decide) (by decide), by decide⟩
    | exact ⟨5, @least_of_certificate (2) 4 5 (by decide) (by decide), by decide⟩
    | exact ⟨13, @least_of_certificate (2) 5 13 (by decide) (by decide), by decide⟩
    | exact ⟨17, @least_of_certificate (2) 6 17 (by decide) (by decide), by decide⟩
    | exact ⟨17, @least_of_certificate (2) 7 17 (by decide) (by decide), by decide⟩
    | exact ⟨17, @least_of_certificate (2) 8 17 (by decide) (by decide), by decide⟩
    | exact ⟨23, @least_of_certificate (4) 6 23 (by decide) (by decide), by decide⟩
    | exact ⟨47, @least_of_certificate (4) 7 47 (by decide) (by decide), by decide⟩
    | exact ⟨47, @least_of_certificate (4) 8 47 (by decide) (by decide), by decide⟩
    | exact ⟨17, @least_of_certificate (6) 8 17 (by decide) (by decide), by decide⟩

end SunTriangular
