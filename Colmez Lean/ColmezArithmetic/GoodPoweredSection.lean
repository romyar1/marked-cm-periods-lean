import ColmezArithmetic.GoodCommon
import ColmezArithmetic.GoodRay

/-!
# One-copy smooth sections at arbitrary integral level
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

attribute [local instance] rayPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

open Local.Ordinary Local.Good Local.SmoothChart MvPowerSeries

variable {I T : Type} [Fintype I] [Fintype T] (v : I → InfinitePlace s.L)
    {P : Parameters I T p.val} {U V G : MvPowerSeries I ℂ_[p.val]} {d l : ℕ}

omit [IsGalois ℚ K] in
theorem smoothSection_of_powered (h : s.SmoothFrame M B p ι v P U)
    (hd : p.val.Coprime d) (hG : G ∈ functions P.u P.zero)
    (he : rescale (fun _ => (d : ℂ_[p.val])) V = U ^ l * G) :
    s.SmoothSection M B p ι v V := by
  have hd₁ : ‖(d : ℂ_[p.val])‖ = 1 := hd.norm_natCast_eq_one _
  let b : valRingCp p.val := ⟨(d : ℂ_[p.val])⁻¹, mem_valRingCp.mpr (by simp [hd₁])⟩
  have hb : (d : ℂ_[p.val]) * b = 1 := mul_inv_cancel₀
    (norm_ne_zero_iff.mp (by rw [hd₁]; exact one_ne_zero))
  let Q := changed (id : I → I) b P
  have hg := smooth_change id b P.zero Q.zero (fun _ => rfl) hG
  obtain ⟨g,hg⟩ := (mem_iff Q.u Q.zero).mp hg
  have hu := s.smoothFrame_change M B p ι v id b l h
  refine ⟨T,inferInstance,Q,_,g,hu,?_⟩
  have hinv : Local.Good.change id b (rescale (fun _ => (d : ℂ_[p.val])) V) = V := by
    have hs := along_has (id : I → I) b
    rw [Local.Good.change,substAlgHom_apply,rescale_eq_subst,
      subst_comp_subst_apply (HasSubst.smul_X _) hs]
    have hx : subst X V = V := by rw [subst_self]; rfl
    conv_rhs => rw [← hx]
    congr 1
    funext i
    simp only [Pi.smul_apply',MvPowerSeries.smul_eq_C_mul,subst_mul hs,subst_C,subst_X hs]
    rw [along,← mul_assoc,← map_mul,hb,map_one,one_mul]
    rfl
  rw [← hinv,he,map_mul,map_pow]
  exact congrArg (_ * ·) hg.symm

end Colmez.ChosenBottom.Stage
