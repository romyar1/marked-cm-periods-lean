import ColmezArithmetic.RankScalar
import ColmezArithmetic.RankGenerator
import ColmezArithmetic.SeparationLiftLevels

/-!
# The residue translations on the actual source space

The central generator at a chosen terminal place is trivial modulo
the auxiliary ideal. It has order exactly `N-1` modulo the integrated
level by the row test. The enlarged level stays free by the two
auxiliary primes, giving the fixed-space bound for the trace kernel.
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

/-- The identity outside the chosen terminal places. -/
def residueScalar (w : FinPlace s.L) : unitary (𝔸f s.L) :=
  if hw : w ∈ places l.N z then
    (generator l.terminal.prime l.terminal.stageSplit hz hw).ν else 1

theorem residueScalar_support (w : FinPlace s.L) (hw : w ∈ places l.N z) :
    (s.residueScalar l z hz w).val ∈ Ô s.L ∧
    ∀ u : FinPlace s.L, u ≠ w → star u ≠ w → (s.residueScalar l z hz w).val u = 1 := by
  rw [residueScalar, dite_eq_left hw]
  exact ⟨Generator.integral _, Generator.support _⟩

include haux in
theorem aux_away_terminal (w : FinPlace s.L) (hw : (l.N : 𝓞 s.L) ∈ w.asIdeal) :
    aux ∉ w.asIdeal := by
  have hc : l.N.Coprime (l.p₀ * l.p₁) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_primes l.terminal.prime l.first.prime).mpr
       (l.first_lt_second.trans l.second_lt_terminal).ne',
     (Nat.coprime_primes l.terminal.prime l.second.prime).mpr l.second_lt_terminal.ne'⟩
  intro h
  exact w.isPrime.notMem_of_isCoprime_of_mem hc.cast hw
    (haux ▸ w.asIdeal.mul_mem_right (star aux) h)

include haux in
theorem scalar_principal (r : ℕ) (w : FinPlace s.L) :
    scalarFin (Rows x r) (s.residueScalar l z hz w) ∈ principalLevel (Rows x r) aux := by
  unfold residueScalar
  split_ifs with hw
  · have hp := (mem_finPlacesAbove_iff l.terminal.prime).mp (Finset.mem_filter.mp hw).1
    exact Generator.principal _ _ (s.aux_away_terminal l aux haux w hp)
      (s.aux_away_terminal l aux haux (star w) (by simpa [mem_star_place] using hp))
  · rw [map_one]
    exact one_mem _

theorem scalar_order (r : ℕ) (w : FinPlace s.L) (hw : w ∈ places l.N z) (i : ℕ) :
    scalarFin (Rows x r) (s.residueScalar l z hz w) ^ i ∈
      (s.integratedLevels hx l z aux hz haux).L r ↔ l.N - 1 ∣ i := by
  have ha := pow_mem (s.scalar_principal l z aux hz haux r w) i
  change _ ∈ principalLevel (Rows x r) aux ⊓ _ ↔ _
  rw [Subgroup.mem_inf, and_iff_right ha, residueScalar, dite_eq_left hw]
  exact Generator.row_order _ _ l.terminal.prime l.terminal.stageSplit hz hw
    (s.distinguishedRow hx r) i

/-- The family of operators on the source level itself. -/
def translations (w : FinPlace s.L) :
    Module.End ℂ (s.sourceSpace hx l (s.integratedLevels hx l z aux hz haux)) :=
  operator (s.diagram hx).input ((s.diagram hx).sourceTwist 0)
    ((s.integratedLevels hx l z aux hz haux).L 0) (s.residueScalar l z hz w)

theorem translation_apply (w : FinPlace s.L) :
    ∃ k ∈ stdLevel s.L (Rows x 0), ∀ φ,
      (s.translations hx l z aux hz haux w φ).val =
        algFormRep (s.diagram hx).input ((s.diagram hx).sourceTwist 0) k φ.val :=
  ⟨_, (s.scalar_principal l z aux hz haux 0 w).1, fun _ ↦ rfl⟩

theorem translation_commute (w v : FinPlace s.L) :
    Commute (s.translations hx l z aux hz haux w) (s.translations hx l z aux hz haux v) :=
  action_commute _ _ _ _ _

theorem translation_pow (w : FinPlace s.L) :
    s.translations hx l z aux hz haux w ^ (l.N - 1) = 1 := by
  apply action_pow
  by_cases hw : w ∈ places l.N z
  · exact (s.scalar_order hx l z aux hz haux 0 w hw _).mpr dvd_rfl
  · simp [residueScalar, hw]

theorem translation_fixed (w : FinPlace s.L) (hw : w ∈ places l.N z) :
    (l.N - 1) * finrank ℂ (LinearMap.ker (difference (V := s.sourceSpace hx l (s.integratedLevels hx l z aux hz haux)) (s.translations hx l z aux hz haux w))) ≤
      finrank ℂ (s.sourceSpace hx l (s.integratedLevels hx l z aux hz haux)) := by
  let K₀ := (s.integratedLevels hx l z aux hz haux).L 0
  let y := scalarFin (Rows x 0) (s.residueScalar l z hz w)
  have hy : y ∈ principalLevel (Rows x 0) aux := s.scalar_principal l z aux hz haux 0 w
  have hle : K₀ ⊔ zpowers y ≤ principalLevel (Rows x 0) aux :=
    sup_le (fun _ h ↦ h.1) (zpowers_le.mpr hy)
  have hopen : IsLevel (K₀ ⊔ zpowers y) :=
    ⟨fun _ h ↦ (hle h).1, Subgroup.isOpen_mono le_sup_left (IsLevel.isOpen (K := K₀))⟩
  exact RankScalar.fixed_dimension _ _ K₀ hy.1
    (fun i ↦ (s.scalar_order hx l z aux hz haux 0 w hw i).mp)
    (LiftSum.free_of_principal l.first.prime l.second.prime l.first_lt_second.ne haux hle)
    (s.integrated_free hx l z aux hz haux 0)

end Colmez.ChosenBottom.Stage
