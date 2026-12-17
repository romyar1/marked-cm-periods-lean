import ColmezArithmetic.TerminalProjection
import ColmezArithmetic.TerminalFactor

/-!
# Reading the global congruence on a marked row at split places
-/
noncomputable section
open New New.Space New.Gf NumberField Valued
open scoped Classical
namespace Colmez.Terminal
open RankScalar
variable {E R : Type} [Field E] [CMType E] [Fintype R] [DecidableEq R]
    {N : ℕ} [hp : Fact N.Prime] {z aux : 𝓞 E} (d : R)

def rowLevel (z aux : 𝓞 E) : Subgroup (Gf E R) :=
  principalLevel R aux ⊓
    (congruenceGL (Ô E ∙ algebraMap (𝓞 E) (𝔸f E) z) (fun _ : Unit => d)).subgroupOf (U 1)

theorem rowLevel_iff (hs : SplitsCompletely E N) (hz : z * star z = N) {k : Gf E R} :
    k ∈ rowLevel d z aux ↔ k ∈ principalLevel R aux ∧ MarkedRow (places N z) d k := by
  have hv (w : FinPlace E) (hw : z ∈ w.asIdeal) : w.intValuation z = WithZero.exp (-1) :=
    hs.intValuation_eq_of_mul_star (hz ▸ w.asIdeal.mul_mem_right (star z) hw)
      (a := z) (c := 1) (by simpa using hz) N.coprime_one_right hw
  constructor
  · rintro ⟨hk,_,hr⟩
    refine ⟨hk,fun w hw b => ?_⟩
    have hu := (places_iff hp.out hz).mp hw
    have he := (sub_one_mem_span_iff_atPlace hk.1).mp (hr () b) w hu
    rwa [hv w hu] at he
  · rintro ⟨hk,hr⟩
    refine ⟨hk,hk.1,fun _ b => (sub_one_mem_span_iff_atPlace hk.1).mpr fun w hw => ?_⟩
    rw [hv w hw]
    exact hr w ((places_iff hp.out hz).mpr hw) b

set_option maxHeartbeats 650000 in
theorem rowLevel_local {P : Finset (FinPlace E)} [hP : IsSplitLevel P N]
    (hs : SplitsCompletely E N) (hz : z * star z = N)
    (hoff : ∀ w : FinPlace E, (N : 𝓞 E) ∈ w.asIdeal → aux ∉ w.asIdeal)
    {k : Gf E R} (hk : k ∈ supportedOn R P) (hi : k ∈ stdLevel E R)
    (hr : MarkedRow (places N z) d k) : k ∈ rowLevel d z aux := by
  have hb : ∀ w ∈ (P : Set (FinPlace E)), aux ∉ w.asIdeal ∧ aux ∉ (star w).asIdeal := by
    intro w hw
    have h := (hP.natCast_mem_iff w).mpr (.inl hw)
    exact ⟨hoff w h,hoff (star w) (by simpa [mem_star_place] using h)⟩
  have hka : k ∈ principalLevel R aux :=
    inf_supportedOn_le_principalLevel (n := R) hb (show k ∈ stdLevel E R ⊓ supportedOn R P from ⟨hi,hk⟩)
  exact (rowLevel_iff d hs hz).mpr ⟨hka,hr⟩

end Colmez.Terminal
