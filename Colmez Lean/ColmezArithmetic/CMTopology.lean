import ColmezArithmetic.CMCompositum

/-!
# The topological definition of CM⁰

On the absolute Galois group, the rational span of the finite CM
classes consists exactly of the locally constant central functions
factoring through the CM compositum whose sum with their conjugate
translate is constant.
-/
noncomputable section
open NumberField SharedLean.CM SharedLean.ScalarRelations
open scoped Classical
namespace Colmez

def absoluteConjugation (ω : Qbar →ₐ[ℚ] ℂ) : AbsoluteAut :=
  restrictAlong ω (Complex.conjAe.restrictScalars ℚ)

def TopologicalCMClass (ω : Qbar →ₐ[ℚ] ℂ) (f : RationalClass) : Prop :=
  IsLocallyConstant f ∧ ThroughCM f ∧ (∀ s g, f (s * g * s⁻¹) = f g) ∧
    ∃ a : ℚ, ∀ g, f g + f (absoluteConjugation ω * g) = a

theorem cmZero_topological (ω : Qbar →ₐ[ℚ] ℂ) (f : RationalClass) :
    f ∈ CMZero ↔ TopologicalCMClass ω f := by
  constructor
  · intro hf
    obtain ⟨K,_,_,_,_,j,v,he,hc,a,ha⟩ := rational_presentation ⟨f,hf⟩
    change f = v ∘ restrictAlong j at he
    subst f
    refine ⟨(restrictAlong_locallyConstant j).comp _,?_,?_,a,?_⟩
    · intro g h e
      exact congrArg v (cmCompositum_agree.mp e ⟨K,j⟩)
    · intro s g
      simp only [Function.comp_apply,map_mul,map_inv,hc]
    · intro g
      simp only [Function.comp_apply,map_mul,absoluteConjugation,restrict_conjugation,ha]
  · rintro ⟨hf,hM,hc,a,ha⟩
    obtain ⟨M,he⟩ := hM.finite hf
    let r := restrictAlong M.j
    choose lift hlift using (restrictAlong_surjective M.j)
    let u : (M.K ≃ₐ[ℚ] M.K) → ℂ := fun g => algebraMap ℚ ℂ (f (lift g))
    have hv (g : AbsoluteAut) : u (r g) = algebraMap ℚ ℂ (f g) :=
      congrArg (algebraMap ℚ ℂ) (he _ _ (hlift _))
    apply (cmZero_iff_fromCMQuotient f).mpr
    refine ⟨M.K,inferInstance,inferInstance,inferInstance,inferInstance,M.j,u,?_,
      ⟨algebraMap ℚ ℂ a,?_⟩,funext fun g => (hv g).symm⟩
    · intro s g
      obtain ⟨x,rfl⟩ := (show Function.Surjective r from restrictAlong_surjective M.j) s
      obtain ⟨y,rfl⟩ := (show Function.Surjective r from restrictAlong_surjective M.j) g
      rw [← map_inv,← map_mul,← map_mul,hv,hv,hc]
    · intro g
      obtain ⟨y,rfl⟩ := (show Function.Surjective r from restrictAlong_surjective M.j) g
      have hbar : r (absoluteConjugation ω) = (conjugation M.K).val := restrict_conjugation M.j ω
      rw [← hbar,← map_mul,hv,hv,← map_add,ha]

end Colmez
