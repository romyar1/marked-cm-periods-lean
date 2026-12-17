import ColmezArithmetic.StageBaseHeight
import Lib.CM.Colmez.HodgeDualIsogeny
import Lib.General.NumberTheory.PadicLimitsValuation

/-!
# An integral comparison scalar controls the original field mean
-/

noncomputable section
namespace Colmez.Arch

open New New.Arakelov Real NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem mean_log_nonneg_of_integral {u : K} (hu : IsIntegral ℤ u) (h₀ : u ≠ 0) :
    0 ≤ mean (fun σ : K →+* ℂ => log ‖σ u‖) := by
  let z : 𝓞 K := ⟨u,hu⟩
  have hz : z ≠ 0 := fun h => h₀ (congrArg (fun x : 𝓞 K => (x : K)) h)
  have hn : Algebra.norm ℤ z ≠ 0 := Algebra.norm_ne_zero_iff.mpr hz
  have he : Algebra.norm ℚ u = (Algebra.norm ℤ z : ℚ) := (Algebra.coe_norm_int z).symm
  rw [mean,sum_log_norm_embeddings _ h₀,he]
  apply div_nonneg _ (by positivity)
  apply log_nonneg
  exact_mod_cast Int.one_le_abs hn

/-- The auxiliary integral scalar need not belong to the coefficient field.
We average on its simple extension and push down the original summand. -/
theorem mean_le_of_integral (σ : K →+* ℂ) (f : (K →+* ℂ) → ℝ)
    {r : ℂ} (hr : IsIntegral ℤ r) (h₀ : r ≠ 0) {H : ℝ}
    (h : ∀ ρ : ℂ ≃+* ℂ, log ‖ρ r‖ + f (ρ.toRingHom.comp σ) ≤ H) :
    mean f ≤ H := by
  let := σ.toAlgebra
  let T := IntermediateField.adjoin K ({r} : Set ℂ)
  let : FiniteDimensional K T := IntermediateField.adjoin.finiteDimensional hr.tower_top
  let : FiniteDimensional ℚ T := Module.Finite.trans K T
  let : NumberField T := {}
  let t : T := ⟨r,IntermediateField.mem_adjoin_simple_self K r⟩
  have ht : IsIntegral ℤ t := by
    obtain ⟨q,hq,he⟩ := hr
    refine ⟨q,hq,?_⟩
    apply T.val.injective
    have hh : T.val.toRingHom.comp (Int.castRingHom T) = Int.castRingHom ℂ :=
      RingHom.ext fun n => by simp
    change T.val.toRingHom (Polynomial.eval₂ (Int.castRingHom T) t q) = T.val.toRingHom 0
    rw [Polynomial.hom_eval₂,hh,map_zero]
    exact he
  have ht₀ : t ≠ 0 := fun e => h₀ (congrArg T.val e)
  let κ := (algebraMap K T).toRatAlgHom
  have he : ∀ γ : T →+* ℂ, log ‖γ t‖ + f (γ.comp κ.toRingHom) ≤ H := by
    intro γ
    obtain ⟨ρ,hρ⟩ := New.exists_ringEquiv_extend rfl T.val.toRingHom γ
      T.val.injective γ.injective
    have hγ : ρ.toRingHom.comp T.val.toRingHom = γ := RingHom.ext hρ
    rw [← hγ]
    exact h ρ
  have hm := mean_mono he
  rw [mean_add,mean_const,mean_extend κ f] at hm
  exact (le_add_of_nonneg_left (mean_log_nonneg_of_integral ht ht₀)).trans hm

end Colmez.Arch
