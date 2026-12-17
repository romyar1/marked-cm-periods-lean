import ColmezArithmetic.SeparationLiftFree
import ColmezArithmetic.StageBranch

/-!
# The integrated levels of the upper lift

At all ranks use the principal level at the two auxiliary primes and
the last-row congruence at the terminal prime. The distinguished row
at the last rank is the coordinate singled out by branching. The
source character is trivial.
-/

noncomputable section
open New New.Space NumberField Matrix Ideal SharedLean.CM
open scoped Classical Matrix
namespace Colmez

namespace LiftSum
variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

private theorem exists_place_of_norm {p q : ℕ} (hp : p.Prime) {a : 𝓞 E}
    (ha : a * star a = (p : 𝓞 E) * q) :
    ∃ w : FinPlace E, (p : ResField w) = 0 ∧ a ∈ w.asIdeal := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨w, hw⟩ := FinPlace.exists_natCast_mem E p
  have hm : a * star a ∈ w.asIdeal := by rw [ha]; exact Ideal.mul_mem_right _ _ hw
  rcases w.isPrime.mem_or_mem hm with h | h
  · refine ⟨w, ?_, h⟩
    simpa using (algebraMap_ResField_eq_zero (w := w)).mpr hw
  · refine ⟨star w, ?_, mem_star_place.mpr h⟩
    have hw' : (p : 𝓞 E) ∈ (star w).asIdeal := mem_star_place.mpr (by simpa using hw)
    simpa using (algebraMap_ResField_eq_zero (w := star w)).mpr hw'

private theorem exists_place_away {p q r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    {a : 𝓞 E} (ha : a * star a = (p : 𝓞 E) * q) :
    ∃ w : FinPlace E, (r : ResField w) ≠ 0 ∧ a ∈ w.asIdeal := by
  obtain ⟨w, hw, h⟩ := exists_place_of_norm hp ha
  obtain ⟨u,v,hc⟩ := ((Nat.coprime_primes hp hr).mpr hne).cast (R := ResField w)
  refine ⟨w, ?_, h⟩
  intro hzero
  simp [hw, hzero] at hc

theorem free_of_principal {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    {a : 𝓞 E} (ha : a * star a = ((p * q : ℕ) : 𝓞 E))
    {K : Subgroup (Gf E n)} [IsLevel K] (hK : K ≤ principalLevel n a) (g : Gf E n) :
    classAut stdRatPoints K g = ⊥ := by
  rw [Nat.cast_mul] at ha
  refine free_of_two_places (fun r hr => ?_) g
  have he : ∃ w : FinPlace E, (r : ResField w) ≠ 0 ∧ a ∈ w.asIdeal := by
    by_cases h : p = r
    · exact exists_place_away hq hr (h ▸ hne.symm) (ha.trans (mul_comm ..))
    · exact exists_place_away hp hr h ha
  obtain ⟨w, hw, ha'⟩ := he
  refine ⟨w, hw, fun y hy => ⟨(hK hy).1, ?_⟩⟩
  exact map_eq_one_of_mem_principalLevel (f := reduceAt w) (hK hy)
    (algebraMap_ResField_eq_zero.mpr ha')

end LiftSum

namespace ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ} (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels)
    (z aux : 𝓞 s.L) (hz : z * star z = l.N)
    (haux : aux * star aux = ((l.p₀ * l.p₁ : ℕ) : 𝓞 s.L))

def distinguishedRow : ∀ r, Rows x r :=
  Function.update (fun r => (⟨k x + r * (Scales.t x + 1) - 1, by
    have := (k_bounds (by omega : 4 ≤ x)).1
    omega⟩ : Rows x r)) (s.diagram hx).m (s.lastRow hx (.inr ()))

@[simp]
theorem distinguishedRow_end : s.distinguishedRow hx (s.diagram hx).m = s.lastRow hx (.inr ()) :=
  Function.update_self ..

def integratedLevel (r : ℕ) : Subgroup (Gf s.L (Rows x r)) :=
  principalLevel (Rows x r) aux ⊓
    (congruenceGL (Ô s.L ∙ algebraMap (𝓞 s.L) (𝔸f s.L) z)
      (fun _ : Unit => s.distinguishedRow hx r)).subgroupOf (U 1)

include hz haux in
theorem integrated_contains (r : ℕ) :
    principalLevel (Rows x r) (↑(l.p₀ * l.p₁ * l.N : ℕ) : 𝓞 s.L) ≤
      s.integratedLevel hx z aux r := by
  rw [Nat.cast_mul, ← hz, ← haux]
  intro g hg
  have hgz : g ∈ principalLevel (Rows x r) z :=
    principalLevel_le_of_dvd (dvd_mul_of_dvd_right (dvd_mul_right ..) _) hg
  exact ⟨principalLevel_le_of_dvd (dvd_mul_of_dvd_left (dvd_mul_right ..) _) hg,
    hgz.imp_right (by simp; exact fun h => h _)⟩

include hz haux in
theorem integrated_level (r : ℕ) : IsLevel (s.integratedLevel hx z aux r) where
  le := fun _ h => h.1.1
  isOpen := Subgroup.isOpen_mono (s.integrated_contains hx l z aux hz haux r)
    (isOpen_principalLevel (Nat.cast_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero l.first.prime.ne_zero l.second.prime.ne_zero) l.terminal.prime.ne_zero)))

include hz haux in
def integratedLevels : s.LevelsData l where
  L := s.integratedLevel hx z aux
  classes := fun r => by
    have := s.integrated_level hx l z aux hz haux r
    exact Fintype.ofFinite _
  contains := fun r _ => s.integrated_contains hx l z aux hz haux r
  χ := 1

instance integrated_isLevel (r : ℕ) : IsLevel ((s.integratedLevels hx l z aux hz haux).L r) :=
  s.integrated_level hx l z aux hz haux r

theorem integrated_free (r : ℕ) (g : Gf s.L (Rows x r)) :
    classAut stdRatPoints ((s.integratedLevels hx l z aux hz haux).L r) g = ⊥ :=
  LiftSum.free_of_principal (K := (s.integratedLevels hx l z aux hz haux).L r)
    l.first.prime l.second.prime l.first_lt_second.ne
    haux (fun _ h => h.1) g

end ChosenBottom.Stage
end Colmez
