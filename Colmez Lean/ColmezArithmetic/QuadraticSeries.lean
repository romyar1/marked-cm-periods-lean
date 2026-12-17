import ColmezArithmetic.AbelianTheta
import ColmezArithmetic.NewmanQuadraticAverage

/-!
# The quadratic character in the mean height

The inducing field for the sign of complex conjugation is the maximal
real subfield. Its ideal series fixes the logarithmic derivative on
the induced character, including the real normalization at zero.
-/
noncomputable section
open SharedLean.CM NumberField IntermediateField TauCeti
open scoped Classical ComplexConjugate
namespace Colmez
variable {G : Type*} [Group G] (c : Conjugation G)

def signLine : Subgroup.zpowers c.val →* ℂ := (Units.coeHom ℂ).comp (conjugationSign c)

theorem signLine_odd : signLine c ⟨c.val,Subgroup.mem_zpowers _⟩ = -1 := by
  simp [signLine, conjugationSign_nontrivial]

theorem signLine_ind [Fintype G] :
    (Subgroup.zpowers c.val).indClassFun (signLine c) = quadraticInd c := by
  let H := Subgroup.zpowers c.val
  have hu : IsUnit (Nat.card H : ℂ) := by
    rw [show Nat.card H = 2 from card_conjugation_subgroup c]
    norm_num
  have hc : (signLine c : H → ℂ) ∈ ClassFunction ℂ H :=
    ClassFunction.mem_iff.mpr fun y x => isClass_line (signLine c) x y
  rw [← inducedQuadratic_character]
  funext g
  rw [Subgroup.indClassFun_eq_natCard_inv_mul_sum H hu hc, inducedQuadratic, character_ind hu]
  simp only [FDRep.char_ofLinearCharacter, signLine, MonoidHom.comp_apply, Units.coeHom_apply]

theorem real_log_of_self_dual [Fintype G] (D : FrobeniusData G) (H : Subgroup G)
    (χ : H →* ℂ) (hd : dual (H.indClassFun χ) = H.indClassFun χ)
    {L : ℂ → ℂ} (hL : Differentiable ℂ L) (hne : L 0 ≠ 0)
    (he : ∀ z : ℂ, 1 < z.re → L z = D.artinExp (H.indClassFun χ) z) :
    D.Z 0 (H.indClassFun χ) = ((logDeriv L 0).re : ℂ) := by
  have hb : ∀ z : ℂ, 1 < z.re → reflected L z = D.artinExp (H.indClassFun χ) z := by
    intro z hz
    have h := D.artinExp_dual (dual_ind_conj H χ) z
    rw [hd] at h
    exact (congrArg conj (he (conj z) hz)).trans h.symm
  have hn : reflected L 0 ≠ 0 := by simpa [reflected]
  have hr := reflected_diff hL
  have ha : D.Z 0 (H.indClassFun χ) = logDeriv L 0 :=
    (FrobeniusData.regular_log (fun s => (hL.analyticAt s).meromorphicAt)
      he (hL.analyticAt 0) hne).value
  have ha' : D.Z 0 (H.indClassFun χ) = logDeriv (reflected L) 0 :=
    (FrobeniusData.regular_log (fun s => (hr.analyticAt s).meromorphicAt)
      hb (hr.analyticAt 0) hn).value
  rw [ha]
  symm
  apply Complex.conj_eq_iff_re.mp
  simpa only [logDeriv, reflected, deriv_conj_conj, Pi.div_apply, Function.comp_apply,
    map_zero, map_div₀] using ha'.symm.trans ha

end Colmez
