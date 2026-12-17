import ColmezArithmetic.RankTranslations
import ColmezArithmetic.RankScalarExact
import ColmezArithmetic.RankSplit

/-!
# Scalar indices and unramified characters at the marked stage

All facts use the same terminal factor and the same auxiliary ideal.
The dimension equality holds separately at each terminal place.
-/

noncomputable section

open New New.Space NumberField SharedLean.CM Module Subgroup
open scoped Classical

namespace Colmez.ChosenBottom.Stage
open Scales RankScalar

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ} (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels)
    (z aux : 𝓞 s.L) (hz : z * star z = l.N)
    (haux : aux * star aux = ((l.p₀ * l.p₁ : ℕ) : 𝓞 s.L))

include hz in
theorem terminal_places_card : (places l.N z).card = s.f :=
  card_places l.terminal.prime l.terminal.stageSplit hz

include haux in
theorem terminal_off {𝔪 : Modulus s.L} (hm : 𝔪.ideal = Ideal.span {aux})
    (w : FinPlace s.L) (hw : w ∈ places l.N z) :
    w ∉ 𝔪.places ∧ star w ∉ 𝔪.places := by
  have hp := (mem_finPlacesAbove_iff l.terminal.prime).mp (Finset.mem_filter.mp hw).1
  have h (u : FinPlace s.L) (hu : (l.N : 𝓞 s.L) ∈ u.asIdeal) : u ∉ 𝔪.places := by
    change ¬ 𝔪.ideal ≤ u.asIdeal
    rw [hm, Ideal.span_singleton_le_iff_mem]
    exact s.aux_away_terminal l aux haux u hu
  exact ⟨h _ hp, h _ (mem_star_place.mpr (by simpa using hp))⟩

include haux in
theorem terminal_unramified [WeilData s.L] {𝔪 : Modulus s.L} (hm : 𝔪.ideal = Ideal.span {aux})
    (u : Auxiliary 𝔪 (m x)) (o H i : ℕ) (n : Type) [Fintype n] (w : FinPlace s.L)
    (hw : w ∈ places l.N z) :
    CharUnramifiedAt (rankTwist (u.μ o H i) n).baseChange.finPart w := by
  obtain ⟨h, h'⟩ := s.terminal_off l z aux haux hm w hw
  exact rank_unramified u o H i n h h'

theorem terminal_index (r : ℕ) (w : FinPlace s.L) (hw : w ∈ places l.N z) :
    let I := (s.integratedLevels hx l z aux hz haux).L r
    I.relIndex (I ⊔ zpowers (scalarFin (Rows x r) (s.residueScalar l z hz w))) = l.N - 1 :=
  scalar_index _ (s.scalar_order hx l z aux hz haux r w hw)

theorem translation_fixed_eq (w : FinPlace s.L) (hw : w ∈ places l.N z) :
    (l.N - 1) * finrank ℂ (LinearMap.ker
      (difference (V := s.sourceSpace hx l (s.integratedLevels hx l z aux hz haux))
        (s.translations hx l z aux hz haux w))) =
      finrank ℂ (s.sourceSpace hx l (s.integratedLevels hx l z aux hz haux)) := by
  let K₀ := (s.integratedLevels hx l z aux hz haux).L 0
  let y := scalarFin (Rows x 0) (s.residueScalar l z hz w)
  have hy : y ∈ principalLevel (Rows x 0) aux := s.scalar_principal l z aux hz haux 0 w
  have hle : K₀ ⊔ zpowers y ≤ principalLevel (Rows x 0) aux :=
    sup_le (fun _ h ↦ h.1) (zpowers_le.mpr hy)
  have hopen : IsLevel (K₀ ⊔ zpowers y) :=
    ⟨fun _ h ↦ (hle h).1, Subgroup.isOpen_mono le_sup_left (IsLevel.isOpen (K := K₀))⟩
  exact RankScalar.fixed_dimension_eq _ _ K₀ hy.1
    (s.scalar_order hx l z aux hz haux 0 w hw)
    (LiftSum.free_of_principal l.first.prime l.second.prime l.first_lt_second.ne haux hle)
    (s.integrated_free hx l z aux hz haux 0)

end Colmez.ChosenBottom.Stage
