import ColmezArithmetic.RankFillingShape
import ColmezArithmetic.RankLevelBounds
import ColmezArithmetic.RankTerminalIdele
import ColmezArithmetic.RankSkew

/-!
# The filling attached to a marked stage

Given the real Bessel systems, all finite, metric and size data
come from the marked stage. The original class level is retained,
and the auxiliary generator selects the places of both primes.
Admissibility is a separate assertion.
-/
noncomputable section
open NumberField New New.Space SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales RankFilling

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (h : a.FillingRoom x) [WeilData s.L]
    (B : InfinitePlace s.L → BesselSystem (s.initialShape hx) (b a.Q x : ℝ) s.f)

set_option maxHeartbeats 1200000 in
def fillingData : Filling s.L (s.initialShape hx) where
  N := l.N
  levelPrime := l.auxiliaryPrime
  piN := terminalIdele l.terminal.prime (s.branch hx l hc).norm
  skewDatum := skew s.L
  b := b a.Q x
  chosenPlaces := l.halves (s.branch hx l hc).aux
  fintypeChosen i := Fintype.ofEquiv (InfinitePlace s.L)
    (Classical.choice (l.halves_equiv (s.branch hx l hc).aux_norm i))
  sourceLevel := (s.levels hx l hc).L 0
  classAut_eq_bot := s.free hx l hc 0
  isLevel_sourceLevel := inferInstanceAs (IsLevel ((s.levels hx l hc).L 0))
  besselSystem := B
  piN_mul_star := terminal_norm l.terminal.prime (s.branch hx l hc).norm
  N_prime := l.terminal.prime
  N_split := terminal_split l.terminal.prime l.terminal.stageSplit (s.branch hx l hc).norm
  piN_mem := terminal_integral l.terminal.prime (s.branch hx l hc).norm
  levelPrime_prime_and_ne := l.prime_ne_N
  le_levelPrime i := (l.prime_size a.Q_pos i).1
  levelPrime_le i := (l.prime_size a.Q_pos i).2
  chosenPlaces_q := l.halves_q
  chosenPlaces_injective := l.halves_inj
  star_notMem_chosenPlaces := l.halves_away (s.branch hx l hc).aux_norm
  M_dvd_iff := l.halves_dvd (s.branch hx l hc).aux_norm
  card_chosenPlaces i := by
    let e := Classical.choice (l.halves_equiv (s.branch hx l hc).aux_norm i)
    let := Fintype.ofEquiv (InfinitePlace s.L) e
    exact (Fintype.card_congr e).symm
  ten_pow_five_le_varrho := s.filling_rank_large hx h
  half_pow_le_inv_pow_six := h.toFillingSize.half_power a.Q_pos (s.filling_length hx)
  mul_finrank_le_pow := s.filling_finrank h hc (s.filling_length hx)
  pow_le_k := s.filling_k_lower hx h
  thousand_mul_le_k := s.filling_k_linear hx h
  k_le_f := s.filling_k_f hx h hc
  mul_rootDiscr_pow_le := by rw [s.shape_k hx]; exact s.filling_root_pow h hc
  numInfPlaces_le_div := s.filling_f_b h hc
  k_le_b := s.filling_k_b hx h
  rootDiscr_le_b := s.filling_root_le h
  succ_le_b := s.filling_r_b hx h
  thousand_le_b := by
    exact_mod_cast (show 1000 ≤ b a.Q x by have := h.huge; have := h.toArchSize.bessel_large; omega)
  one_le_b := by exact_mod_cast b_pos a.Q_pos x
  M_le_b_pow := (l.product_size a.Q_pos).2
  le_M := (l.product_size a.Q_pos).1
  five_le_N := l.terminal_lower a.Q_pos h.toArchSize
  pow_chain := s.filling_pow_chain hx h

theorem fillingData_M : (s.fillingData hx l hc h B).M = l.p₀ * l.p₁ := rfl

theorem fillingData_N : (s.fillingData hx l hc h B).N = l.N := rfl

theorem fillingData_b : (s.fillingData hx l hc h B).b = (b a.Q x : ℝ) := rfl

theorem fillingData_level : (s.fillingData hx l hc h B).sourceLevel = (s.levels hx l hc).L 0 := rfl

theorem fillingData_mem (p : Places (s.fillingData hx l hc h B)) :
    (s.branch hx l hc).aux ∈ (place (s.fillingData hx l hc h B) p).asIdeal := p.2.prop.1

theorem fillingData_defect (hi : (WeilData.α (E := s.L))⁻¹.val ∈ Ô s.L) :
    (s.fillingData hx l hc h B).defectIdele⁻¹.val ∈ Ô s.L :=
  defect_inv_integral s.L hi

end Colmez.ChosenBottom.Stage
