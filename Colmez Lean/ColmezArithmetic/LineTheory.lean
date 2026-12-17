import ColmezArithmetic.ArtinTheory
import ColmezArithmetic.LineInduction

/-!
# Reduction of the analytic arguments to odd abelian characters

Only linear statements about logarithmic derivatives are transported
by induction. We never take fractional powers of meromorphic functions.
The dual is regular at zero by reflection, and all the continuations
are fixed by their values on the open half-plane.
-/
noncomputable section
open NumberField SharedLean.CM SharedLean.Artin
open scoped Classical Real
namespace Colmez
variable {G : Type*} [Group G] [Fintype G] (D : FrobeniusData G) (μ : Functional G)

/-- The regular subspaces paired by the functional equation. -/
def reflectionSpace : Submodule ℂ (G → ℂ) where
  carrier := {u | (∀ s : ℂ, 1 ≤ s.re → u ∈ regularSpace D.eulerLog s) ∧
    dual u ∈ regularSpace D.eulerLog 0 ∧
    D.Z 0 (dual u) + μ u =
      -D.Z 1 u + u 1 * ((Real.eulerMascheroniConstant : ℂ) + Real.log (2 * π))}
  zero_mem' := by
    refine ⟨fun _ _ => Submodule.zero_mem _, ?_, ?_⟩
    · rw [map_zero]
      exact Submodule.zero_mem _
    · simp
  add_mem' := by
    rintro u v ⟨h, h₀, he⟩ ⟨k, k₀, ke⟩
    refine ⟨fun s hs => Submodule.add_mem _ (h s hs) (k s hs),
      by rw [map_add]; exact Submodule.add_mem _ h₀ k₀, ?_⟩
    simp only [map_add, Pi.add_apply]
    linear_combination he + ke
  smul_mem' := by
    rintro a u ⟨h, h₀, he⟩
    refine ⟨fun s hs => Submodule.smul_mem _ _ (h s hs),
      by rw [map_smul]; exact Submodule.smul_mem _ _ h₀, ?_⟩
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    linear_combination a * he

variable {D μ} {u : G → ℂ}

theorem reflection_of_pair {n : ℕ} (hn : u 1 = (n : ℂ))
    {L M : ℂ → ℂ} {ε : ℂ} (hL : Meromorphic L) (hM : Meromorphic M)
    (eL : ∀ z : ℂ, 1 < z.re → L z = D.artinExp u z)
    (eM : ∀ z : ℂ, 1 < z.re → M z = D.artinExp (dual u) z)
    (hb : ∀ z : ℂ, z.re = 1 → AnalyticAt ℂ L z ∧ L z ≠ 0)
    (hε : ε ≠ 0) (hfe : CompletedEquation n (μ u) ε L M) :
    u ∈ reflectionSpace D μ := by
  obtain ⟨ha, hnz⟩ := hb 1 rfl
  obtain ⟨hd, hm, he⟩ := logDeriv_of_completed hε ha.differentiableAt hnz hfe
  have h₀ := FrobeniusData.regular_log hM eM (regular_of_differentiable hM hd) hm
  have h₁ := FrobeniusData.regular_log hL eL ha hnz
  refine ⟨fun z hz => ?_, ⟨_, h₀⟩, ?_⟩
  · obtain ⟨hz₁, hz₂⟩ := hz.eq_or_lt.elim (fun h => hb z h.symm)
      (FrobeniusData.regular_right hL eL)
    exact ⟨_, FrobeniusData.regular_log hL eL hz₁ hz₂⟩
  · rw [FrobeniusData.Z, FrobeniusData.Z, h₀.value, h₁.value, hn]
    exact he

theorem regular_of_reflection (h : u ∈ reflectionSpace D μ) : ArtinRegular D D.Z u := by
  constructor
  · intro s hs
    obtain ⟨f, hf⟩ := h.1 s hs.ge
    exact hf.analytic.congr hf.germ.symm
  · intro s hs
    obtain ⟨f, hf⟩ := h.1 s hs.le
    change D.eulerFunctional hs u = -continuation D.eulerLog s u
    rw [hf.value, hf.agrees s hs, FrobeniusData.eulerLog, LinearMap.neg_apply, neg_neg]

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
local notation "G₀" => (K ≃ₐ[ℚ] K)
local notation "c" => (conjugation K)

/-- Odd one-dimensional Euler factors induced from abelian subgroups.
The analytic inputs are needed for these functions only. -/
def LineTheory : Prop :=
  ∀ (x : G₀) (ρ : Representation ℂ (pairGroup c x) (Fin 1 → ℂ)),
    ρ ⟨(conjugation K).val, pair_contains c x⟩ = -1 →
    let χ := (pairGroup c x).indClassFun ρ.character
    ∃ (L M : ℂ → ℂ) (ε : ℂ),
      Meromorphic L ∧ Meromorphic M ∧
      (∀ z : ℂ, 1 < z.re → L z = (arithmeticData K).artinExp χ z) ∧
      (∀ z : ℂ, 1 < z.re → M z = (arithmeticData K).artinExp (dual χ) z) ∧
      (∀ z : ℂ, z.re = 1 → AnalyticAt ℂ L z ∧ L z ≠ 0) ∧
      ε ≠ 0 ∧ CompletedEquation (pairGroup c x).index (conductor K χ) ε L M

variable {K}

theorem LineTheory.reflect (h : LineTheory K) {v : G₀ → ℂ}
    (hv : IsClass v) (ho : ∀ x, v ((conjugation K).val * x) = -v x) :
    v ∈ reflectionSpace (arithmeticData K) (conductor K) := by
  refine odd_line_induction c (P := fun w => w ∈ reflectionSpace (arithmeticData K) (conductor K))
    (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) (fun a _ => Submodule.smul_mem _ a)
    ?_ hv ho
  intro x ρ hρ
  obtain ⟨L, M, ε, hL, hM, eL, eM, hb, hε, hfe⟩ := h x ρ hρ
  exact reflection_of_pair (degree_ind_line _ _) hL hM eL eM hb hε hfe

theorem LineTheory.functionalEquation (h : LineTheory K) :
    OddFunctionalEquation c (artinZ K 0) (artinZ K 1) (conductor K) :=
  fun _ hv ho => (h.reflect hv ho).2.2

theorem LineTheory.newman (h : LineTheory K) (S : (conjugation K).CMType) (τ : G₀) :
    NewmanEstimates (arithmeticData K) S.val τ (artinZ K) := by
  have he : oddPart (marked S.val τ) ∈ reflectionSpace (arithmeticData K) (conductor K) := by
    apply h.reflect
    · intro y g
      have hg : IsClass (marked S.val τ : G₀ → ℂ) := av_class _
      simp only [oddPart, Pi.sub_apply, Pi.smul_apply, hg y g, Pi.one_apply]
    · intro g
      simp only [oddPart, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
      linear_combination 2 * (conjugation K).marked_pair S τ g
  have hr := regular_of_reflection he
  exact ⟨hr.1, hr.2⟩

end Colmez
