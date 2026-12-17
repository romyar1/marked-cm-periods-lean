import ColmezArithmetic.SeparationVacuumTaylor
import Mathlib.Data.Finsupp.Multiset

/-!
# Rigidity of a similitude frame germ

Subtracting two comparison identities and factoring a difference
of powers gives the same triangular coefficient relation as a formal
logarithm. The argument avoids any chosen branch of a logarithm.
-/

noncomputable section
open New MvPowerSeries Finset
open scoped Classical
namespace Colmez.Vacuum

variable {I : Type} {q : I → ℂ} {N : ℕ}

def Separating (q : I → ℂ) (N : ℕ) : Prop :=
  ∀ d : I →₀ ℕ, (d.prod fun i k => q i ^ k) ≠ (N : ℂ)

theorem separating_of_norm (hN : 1 < N) (hn : ∀ i, ‖q i‖ ^ 2 = N)
    (hp : ∀ i j, q i * q j ≠ (N : ℂ)) : Separating q N := by
  intro d hd
  have he : (N : ℝ) ^ d.toMultiset.card = (N : ℝ) ^ 2 := by
    have hu := congrArg (fun z : ℂ => ‖z‖ ^ 2) hd
    simp only [Complex.norm_natCast, Finsupp.prod, norm_prod, norm_pow, ← prod_pow] at hu
    have hh (i : I) : (‖q i‖ ^ d i) ^ 2 = (N : ℝ) ^ d i := by
      rw [← pow_mul, mul_comm, pow_mul, hn]
    simp only [hh, prod_pow_eq_pow_sum] at hu
    rw [Finsupp.card_toMultiset]
    exact hu
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hc : d.toMultiset.card = 2 := (pow_right_inj₀ (zero_lt_one.trans hN') hN'.ne').mp he
  obtain ⟨i,j,hij⟩ := Multiset.card_eq_two.mp hc
  have hs : d = Finsupp.single i 1 + Finsupp.single j 1 := by
    apply Multiset.toFinsupp.symm.injective
    change d.toMultiset = Finsupp.toMultiset _
    rw [map_add, Finsupp.toMultiset_single, Finsupp.toMultiset_single, one_smul, one_smul, hij]
    rfl
  rw [hs, Finsupp.prod_add_index' (fun i => pow_zero _) (fun i => pow_add _)] at hd
  simp [Finsupp.prod] at hd
  exact hp i j hd

theorem Separating.map (h : Separating q N) (σ : ℂ →+* ℂ) : Separating (σ ∘ q) N := by
  intro d hd
  apply h d
  apply σ.injective
  simpa only [map_natCast, Finsupp.prod, map_prod, map_pow, Function.comp_apply] using hd

private theorem eq_zero_of_rescale {F U : MvPowerSeries I ℂ} (h : Separating q N)
    (hu : U.constantCoeff = (N : ℂ)) (he : rescale q F = U * F) : F = 0 := by
  ext d
  rw [map_zero]
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    have hd := congrArg (coeff d) he
    rw [coeff_rescale, coeff_mul, sum_eq_single ((0 : I →₀ ℕ), d)] at hd
    · rw [coeff_zero_eq_constantCoeff_apply, hu] at hd
      exact (mul_eq_mul_right_iff.mp hd).resolve_left (h d)
    · rintro ⟨i,j⟩ hij hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      subst d
      have hi : i ≠ 0 := by intro h; subst i; simp at hne
      rw [ih j (lt_add_of_pos_left _ (pos_iff_ne_zero.mpr hi)), mul_zero]
    · simp

/-- For a fixed rigidified algebraic comparison U, the functional
equation has at most one unit-normalized formal solution. -/
theorem frame_unique {F G U : MvPowerSeries I ℂ} (h : Separating q N)
    (hf : F.constantCoeff = 1) (hg : G.constantCoeff = 1) (hu : U.constantCoeff = 1)
    (ef : rescale q F = U * F ^ N) (eg : rescale q G = U * G ^ N) : F = G := by
  let K := U * ∑ i ∈ range N, F ^ i * G ^ (N - 1 - i)
  have hk : K.constantCoeff = (N : ℂ) := by simp [K,hf,hg,hu]
  apply sub_eq_zero.mp
  refine eq_zero_of_rescale h hk ?_
  rw [map_sub, ef, eg, ← mul_sub, show K = _ from rfl, mul_assoc, geom_sum₂_mul]

theorem frame_transport {F G U : MvPowerSeries I ℂ} (σ : ℂ →+* ℂ) (h : Separating q N)
    (hf : F.constantCoeff = 1) (hg : G.constantCoeff = 1) (hu : U.constantCoeff = 1)
    (ef : rescale q F = U * F ^ N) (eg : rescale (σ ∘ q) G = U.map σ * G ^ N) :
    F.map σ = G := by
  refine frame_unique (U := U.map σ) (h.map σ) (by simp [hf]) hg (by simp [hu]) ?_ eg
  have he : rescale (σ ∘ q) (F.map σ) = (rescale q F).map σ := by
    ext a
    simp [coeff_rescale, Finsupp.prod]
  rw [he, ef, map_mul, map_pow]

end Colmez.Vacuum
