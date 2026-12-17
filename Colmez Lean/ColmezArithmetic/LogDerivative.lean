import SharedLean.Artin.Continuation
import ColmezArithmetic.NewmanRanks

/-!
# The logarithmic derivative determined by the Euler coefficients

At every regular point the value is forced by meromorphic continuation.
In particular the normalization at the trivial character is a theorem
for the functional used here.
-/
noncomputable section
open SharedLean.Artin ArithmeticFunction Filter Topology
open scoped Classical
namespace Colmez

theorem meromorphic_zeta : Meromorphic riemannZeta := by
  intro s
  by_cases h : s = 1
  · subst s
    have hf : MeromorphicAt completedRiemannZeta 1 := by
      have he : completedRiemannZeta = completedRiemannZeta₀ - (fun z => 1 / z) -
          (fun z => 1 / (1 - z)) := funext completedRiemannZeta_eq
      rw [he]
      have ho := MeromorphicAt.const (1 : ℂ) (1 : ℂ)
      have hi := MeromorphicAt.id (1 : ℂ)
      exact ((differentiable_completedZeta₀.analyticAt 1).meromorphicAt.sub
        (ho.div hi)).sub (ho.div (ho.sub hi))
    apply (hf.mul (Complex.differentiable_Gammaℝ_inv.analyticAt _).meromorphicAt).congr
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds
      (show (1 : ℂ) ∈ ({0}ᶜ : Set ℂ) from one_ne_zero))] with z hz
    exact (riemannZeta_def_of_ne_zero hz).trans (div_eq_mul_inv _ _) |>.symm
  exact (analyticOn_riemannZeta s h).meromorphicAt

theorem regular_of_differentiable {f : ℂ → ℂ} (hm : Meromorphic f) {s : ℂ}
    (hf : DifferentiableAt ℂ f s) : AnalyticAt ℂ f s := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [eventually_nhdsWithin_iff.mp (hm s).eventually_analyticAt] with z hz
  by_cases h : z = s
  · exact h.symm ▸ hf
  exact (hz h).differentiableAt

namespace FrobeniusData
variable {G : Type*} [Group G] [Fintype G] (D : FrobeniusData G)

def eulerLog (z : ℂ) (hz : 1 < z.re) : Functional G := -D.eulerFunctional hz

def Z (s : ℂ) : Functional G := continuation D.eulerLog s

theorem zero_trivial : D.Z 0 1 = deriv riemannZeta 0 / riemannZeta 0 := by
  have hz : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
  have ha := analyticOn_riemannZeta 0 (by simp)
  apply Regular.value (F := D.eulerLog) (u := 1) (s := 0) (f := logDeriv riemannZeta)
  refine ⟨meromorphic_zeta.deriv.div meromorphic_zeta, ha.deriv.div ha hz, ?_⟩
  intro z h
  have he : eulerCoeff (D.coeff 1) = fun n => (vonMangoldt n : ℂ) := by
    funext n
    simp [eulerCoeff, coeff, inertiaMean, Fintype.card_ne_zero]
  change deriv riemannZeta z / riemannZeta z = -LSeries (eulerCoeff (D.coeff 1)) z
  rw [he, LSeries_vonMangoldt_eq_deriv_riemannZeta_div h, neg_div, neg_neg]

variable {D} {L : ℂ → ℂ} {u : G → ℂ} {s : ℂ}

theorem regular_log (hm : Meromorphic L) (he : ∀ z : ℂ, 1 < z.re → L z = D.artinExp u z)
    (ha : AnalyticAt ℂ L s) (hn : L s ≠ 0) :
    Regular D.eulerLog s u (logDeriv L) :=
  ⟨hm.deriv.div hm, ha.deriv.div ha hn, fun _ hz => D.logDeriv_of_eq_artinExp he hz⟩

theorem regular_right (hm : Meromorphic L) (he : ∀ z : ℂ, 1 < z.re → L z = D.artinExp u z)
    (hs : 1 < s.re) : AnalyticAt ℂ L s ∧ L s ≠ 0 := by
  have h : L =ᶠ[𝓝 s] D.artinExp u := by
    filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds hs]
      with z hz using he z hz
  have h' := LSeries_hasDerivAt (s := s)
    ((D.artinLog_abscissa_le u).trans_lt (EReal.coe_lt_coe_iff.mpr hs))
  exact ⟨regular_of_differentiable hm (h'.cexp.differentiableAt.congr_of_eventuallyEq h),
    (he s hs).symm ▸ Complex.exp_ne_zero _⟩

theorem continuation_of_euler {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (hD : D.Normalizes) {ρ : Representation ℂ G V}
    (hm : Meromorphic L) (he : ∀ z : ℂ, 1 < z.re → L z = D.artinExp ρ.character z)
    (hb : ∀ z : ℂ, z.re = 1 → AnalyticAt ℂ L z ∧ L z ≠ 0) :
    ArtinContinuation hD D.Z ρ L := by
  refine ⟨fun z hz => ?_, hb, fun z hz => ?_⟩
  · rw [frobeniusLogCoeff_eq, he z hz, artinExp]
  obtain ⟨ha, hn⟩ := hz.eq_or_lt.elim (fun h => hb z h.symm) (regular_right hm he)
  exact (regular_log hm he ha hn).germ

end FrobeniusData
end Colmez
