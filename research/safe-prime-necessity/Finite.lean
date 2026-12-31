import Stronger

namespace SunTriangular

theorem intervalCertificate {c : ℤ} {l r m n : ℕ} (hl : l ≤ n) (hr : n ≤ r)
    (hm : separates c r m) (hsmall : ∀ d : Fin m, ¬ separates c l d.val) :
    sunPowerLeast c n m := by
  refine ⟨?_, ?_⟩
  · have hs := (separates_iff c r m).mp hm
    exact ⟨hs.1, fun i j hi hij hj => hs.2 i j hi hij (hj.trans hr)⟩
  · intro d hd
    by_contra! hlt
    exact hsmall ⟨d,hlt⟩ ((separates_iff c l d).mpr
      ⟨hd.1, fun i j hi hij hj => hd.2 i j hi hij (hj.trans hl)⟩)

private theorem row0 : separates (-14) 16 17 ∧
    ∀ d : Fin 17, ¬ separates (-14) 16 d.val := by decide

private theorem row1 : separates (-12) 16 17 ∧
    ∀ d : Fin 17, ¬ separates (-12) 14 d.val := by decide

private theorem row2 : separates (-10) 16 17 ∧
    ∀ d : Fin 17, ¬ separates (-10) 12 d.val := by decide

private theorem row3 : separates (-9) 13 47 ∧
    ∀ d : Fin 47, ¬ separates (-9) 11 d.val := by decide

private theorem row4 : separates (-9) 16 59 ∧
    ∀ d : Fin 59, ¬ separates (-9) 14 d.val := by decide

private theorem row5 : separates (-8) 13 47 ∧
    ∀ d : Fin 47, ¬ separates (-8) 10 d.val := by decide

private theorem row6 : separates (-8) 15 59 ∧
    ∀ d : Fin 59, ¬ separates (-8) 14 d.val := by decide

private theorem row7 : separates (-8) 16 83 ∧
    ∀ d : Fin 83, ¬ separates (-8) 16 d.val := by decide

private theorem row8 : separates (-7) 16 17 ∧
    ∀ d : Fin 17, ¬ separates (-7) 9 d.val := by decide

private theorem row9 : separates (-6) 16 17 ∧
    ∀ d : Fin 17, ¬ separates (-6) 9 d.val := by decide

private theorem row10 : separates (-4) 13 47 ∧
    ∀ d : Fin 47, ¬ separates (-4) 9 d.val := by decide

private theorem row11 : separates (-4) 16 59 ∧
    ∀ d : Fin 59, ¬ separates (-4) 14 d.val := by decide

private theorem row12 : separates (-2) 13 47 ∧
    ∀ d : Fin 47, ¬ separates (-2) 9 d.val := by decide

private theorem row13 : separates (-2) 15 59 ∧
    ∀ d : Fin 59, ¬ separates (-2) 14 d.val := by decide

private theorem row14 : separates (-2) 16 83 ∧
    ∀ d : Fin 83, ¬ separates (-2) 16 d.val := by decide

private theorem row15 : separates (2) 12 47 ∧
    ∀ d : Fin 47, ¬ separates (2) 9 d.val := by decide

private theorem row16 : separates (2) 16 59 ∧
    ∀ d : Fin 59, ¬ separates (2) 13 d.val := by decide

private theorem row17 : separates (4) 12 47 ∧
    ∀ d : Fin 47, ¬ separates (4) 9 d.val := by decide

private theorem row18 : separates (4) 15 59 ∧
    ∀ d : Fin 59, ¬ separates (4) 13 d.val := by decide

private theorem row19 : separates (4) 16 83 ∧
    ∀ d : Fin 83, ¬ separates (4) 16 d.val := by decide

private theorem row20 : separates (6) 16 17 ∧
    ∀ d : Fin 17, ¬ separates (6) 9 d.val := by decide

private theorem row21 : separates (7) 16 17 ∧
    ∀ d : Fin 17, ¬ separates (7) 9 d.val := by decide

private theorem row22 : separates (8) 12 47 ∧
    ∀ d : Fin 47, ¬ separates (8) 10 d.val := by decide

private theorem row23 : separates (8) 16 59 ∧
    ∀ d : Fin 59, ¬ separates (8) 13 d.val := by decide

private theorem row24 : separates (9) 12 47 ∧
    ∀ d : Fin 47, ¬ separates (9) 11 d.val := by decide

private theorem row25 : separates (9) 15 59 ∧
    ∀ d : Fin 59, ¬ separates (9) 13 d.val := by decide

private theorem row26 : separates (9) 16 83 ∧
    ∀ d : Fin 83, ¬ separates (9) 16 d.val := by decide

private theorem row27 : separates (10) 16 17 ∧
    ∀ d : Fin 17, ¬ separates (10) 12 d.val := by decide

private theorem row28 : separates (12) 16 17 ∧
    ∀ d : Fin 17, ¬ separates (12) 14 d.val := by decide

private theorem row29 : separates (14) 16 17 ∧
    ∀ d : Fin 17, ¬ separates (14) 16 d.val := by decide

theorem primeThroughSixteen {c : ℤ} (hc : 1 < |c|)
    (h₁ : ¬ c ≡ 3 [ZMOD 8]) (h₂ : ¬ -c ≡ 3 [ZMOD 8])
    {n : ℕ} (hn : c.natAbs + 1 < n) (hmax : n ≤ 16) :
    ∃ m, sunPowerLeast c n m ∧ m.Prime := by
  by_cases hmin : n ≤ 8
  · exact prime_through_eight hc h₁ h₂ hn hmin
  have hbound : c.natAbs ≤ 14 := by omega
  have hlo : -14 ≤ c := by omega
  have hhi : c ≤ 14 := by omega
  interval_cases c <;> norm_num [Int.ModEq] at *
  all_goals interval_cases n
  all_goals
    first
    | exact ⟨17, intervalCertificate (l := 16) (r := 16) (by decide) (by decide) row0.1 row0.2, by decide⟩
    | exact ⟨17, intervalCertificate (l := 14) (r := 16) (by decide) (by decide) row1.1 row1.2, by decide⟩
    | exact ⟨17, intervalCertificate (l := 12) (r := 16) (by decide) (by decide) row2.1 row2.2, by decide⟩
    | exact ⟨47, intervalCertificate (l := 11) (r := 13) (by decide) (by decide) row3.1 row3.2, by decide⟩
    | exact ⟨59, intervalCertificate (l := 14) (r := 16) (by decide) (by decide) row4.1 row4.2, by decide⟩
    | exact ⟨47, intervalCertificate (l := 10) (r := 13) (by decide) (by decide) row5.1 row5.2, by decide⟩
    | exact ⟨59, intervalCertificate (l := 14) (r := 15) (by decide) (by decide) row6.1 row6.2, by decide⟩
    | exact ⟨83, intervalCertificate (l := 16) (r := 16) (by decide) (by decide) row7.1 row7.2, by decide⟩
    | exact ⟨17, intervalCertificate (l := 9) (r := 16) (by decide) (by decide) row8.1 row8.2, by decide⟩
    | exact ⟨17, intervalCertificate (l := 9) (r := 16) (by decide) (by decide) row9.1 row9.2, by decide⟩
    | exact ⟨47, intervalCertificate (l := 9) (r := 13) (by decide) (by decide) row10.1 row10.2, by decide⟩
    | exact ⟨59, intervalCertificate (l := 14) (r := 16) (by decide) (by decide) row11.1 row11.2, by decide⟩
    | exact ⟨47, intervalCertificate (l := 9) (r := 13) (by decide) (by decide) row12.1 row12.2, by decide⟩
    | exact ⟨59, intervalCertificate (l := 14) (r := 15) (by decide) (by decide) row13.1 row13.2, by decide⟩
    | exact ⟨83, intervalCertificate (l := 16) (r := 16) (by decide) (by decide) row14.1 row14.2, by decide⟩
    | exact ⟨47, intervalCertificate (l := 9) (r := 12) (by decide) (by decide) row15.1 row15.2, by decide⟩
    | exact ⟨59, intervalCertificate (l := 13) (r := 16) (by decide) (by decide) row16.1 row16.2, by decide⟩
    | exact ⟨47, intervalCertificate (l := 9) (r := 12) (by decide) (by decide) row17.1 row17.2, by decide⟩
    | exact ⟨59, intervalCertificate (l := 13) (r := 15) (by decide) (by decide) row18.1 row18.2, by decide⟩
    | exact ⟨83, intervalCertificate (l := 16) (r := 16) (by decide) (by decide) row19.1 row19.2, by decide⟩
    | exact ⟨17, intervalCertificate (l := 9) (r := 16) (by decide) (by decide) row20.1 row20.2, by decide⟩
    | exact ⟨17, intervalCertificate (l := 9) (r := 16) (by decide) (by decide) row21.1 row21.2, by decide⟩
    | exact ⟨47, intervalCertificate (l := 10) (r := 12) (by decide) (by decide) row22.1 row22.2, by decide⟩
    | exact ⟨59, intervalCertificate (l := 13) (r := 16) (by decide) (by decide) row23.1 row23.2, by decide⟩
    | exact ⟨47, intervalCertificate (l := 11) (r := 12) (by decide) (by decide) row24.1 row24.2, by decide⟩
    | exact ⟨59, intervalCertificate (l := 13) (r := 15) (by decide) (by decide) row25.1 row25.2, by decide⟩
    | exact ⟨83, intervalCertificate (l := 16) (r := 16) (by decide) (by decide) row26.1 row26.2, by decide⟩
    | exact ⟨17, intervalCertificate (l := 12) (r := 16) (by decide) (by decide) row27.1 row27.2, by decide⟩
    | exact ⟨17, intervalCertificate (l := 14) (r := 16) (by decide) (by decide) row28.1 row28.2, by decide⟩
    | exact ⟨17, intervalCertificate (l := 16) (r := 16) (by decide) (by decide) row29.1 row29.2, by decide⟩

end SunTriangular
