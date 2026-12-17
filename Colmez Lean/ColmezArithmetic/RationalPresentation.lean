import ColmezArithmetic.RationalCM
import ColmezArithmetic.SeparationHostField
import ColmezArithmetic.HostParameters
import ColmezArithmetic.TwoHostTheorem

/-!
# One finite presentation of a rational CM class

Two given embeddings into the fixed algebraic closure factor through a
single finite Galois CM extension. Inflation respects complex conjugation,
so sums and rational multiples are represented on finite CM quotients.
-/
noncomputable section
open NumberField SharedLean.CM SharedLean.ScalarRelations New
open scoped Classical
namespace Colmez

theorem common_galois_cm {K L : Type} [Field K] [NumberField K] [IsCMField K]
    [Field L] [NumberField L] [IsCMField L] (j : K →ₐ[ℚ] Qbar) (k : L →ₐ[ℚ] Qbar) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsGalois ℚ M) (_ : IsCMField M)
      (ι : M →ₐ[ℚ] Qbar) (a : K →ₐ[ℚ] M) (b : L →ₐ[ℚ] M), ι.comp a = j ∧ ι.comp b = k := by
  let ω : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨S,_,_,_,a,b,ha,hb⟩ := HostField.common (ω.comp j) (ω.comp k)
  obtain ⟨M,_,_,_,_,ι,ρ,hρ⟩ := exists_cm_splitting ω S.val
  refine ⟨M,inferInstance,inferInstance,inferInstance,inferInstance,ι,ρ.comp a,ρ.comp b,?_,?_⟩
  · exact AlgHom.ext fun x => ω.injective
      ((AlgHom.congr_fun hρ (a x)).trans (AlgHom.congr_fun ha x))
  · exact AlgHom.ext fun x => ω.injective
      ((AlgHom.congr_fun hρ (b x)).trans (AlgHom.congr_fun hb x))

theorem pullAlong_class_balanced {K L : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsCMField K] [Field L] [NumberField L] [IsCMField L] (φ : K →ₐ[ℚ] L)
    {u : (K ≃ₐ[ℚ] K) → ℂ} (hc : IsClass u) (hb : (conjugation K).Balanced u) :
    IsClass (pullAlong φ u) ∧ (conjugation L).Balanced (pullAlong φ u) := by
  obtain ⟨a,ha⟩ := hb
  refine ⟨?_,a,?_⟩
  · intro s g
    change u (restrictAlong φ (s * g * s⁻¹)) = u (restrictAlong φ g)
    rw [map_mul,map_mul,map_inv,hc]
  · intro g
    change u (restrictAlong φ g) + u (restrictAlong φ ((conjugation L).val * g)) = a
    rw [map_mul,restrictAlong_conjugation,ha]

theorem FromCMQuotient.one : FromCMQuotient 1 := by
  obtain ⟨D⟩ := host_parameters ℚ
  refine ⟨galoisClosureC D.F,inferInstance,inferInstance,inferInstance,inferInstance,
    IsAlgClosed.lift,1,fun _ _ => rfl,⟨1 + 1,fun _ => rfl⟩,tateClass_cast⟩

theorem FromCMQuotient.smul {f : RationalClass} (h : FromCMQuotient f) (r : ℚ) :
    FromCMQuotient (r • f) := by
  obtain ⟨K,hK,nK,gK,cK,j,u,hc,⟨a,ha⟩,he⟩ := h
  refine ⟨K,hK,nK,gK,cK,j,r • u,?_,⟨r • a,?_⟩,?_⟩
  · intro s g
    exact congrArg (fun z : ℂ => r • z) (hc s g)
  · intro g
    rw [Pi.smul_apply,Pi.smul_apply,← smul_add,ha]
  · rw [map_smul,he]
    rfl

theorem FromCMQuotient.add {f g : RationalClass} (hf : FromCMQuotient f)
    (hg : FromCMQuotient g) : FromCMQuotient (f + g) := by
  obtain ⟨K,_,_,_,_,j,u,hc,hb,he⟩ := hf
  obtain ⟨L,_,_,_,_,k,v,hc',hb',he'⟩ := hg
  obtain ⟨M,hM,nM,gM,cM,ι,a,b,rfl,rfl⟩ := common_galois_cm j k
  obtain ⟨hu,r,hr⟩ := pullAlong_class_balanced a hc hb
  obtain ⟨hv,t,ht⟩ := pullAlong_class_balanced b hc' hb'
  refine ⟨M,hM,nM,gM,cM,ι,pullAlong a u + pullAlong b v,?_,⟨r + t,?_⟩,?_⟩
  · intro s x
    exact congrArg₂ (· + ·) (hu s x) (hv s x)
  · intro x
    rw [Pi.add_apply,Pi.add_apply,add_add_add_comm,hr,ht]
  · rw [map_add,he,he',map_add]
    funext x
    change u (restrictAlong (ι.comp a) x) + v (restrictAlong (ι.comp b) x) =
      u (restrictAlong a (restrictAlong ι x)) + v (restrictAlong b (restrictAlong ι x))
    rw [restrictAlong_comp,restrictAlong_comp]

theorem cmZero_iff_fromCMQuotient (f : RationalClass) : f ∈ CMZero ↔ FromCMQuotient f := by
  refine ⟨fun h => ?_,fun h => Submodule.subset_span (Or.inr h)⟩
  unfold CMZero at h
  induction h using Submodule.span_induction with
  | mem g hg =>
    rcases hg with rfl | hg
    · exact FromCMQuotient.one
    exact hg
  | zero => simpa only [zero_smul] using FromCMQuotient.one.smul 0
  | add _ _ _ _ ha hb => exact ha.add hb
  | smul a _ _ h => exact h.smul a

/-- The representative on the finite group can itself be taken rational. -/
theorem rational_presentation (f : CMZero) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K) (_ : IsCMField K)
      (j : K →ₐ[ℚ] Qbar) (v : (K ≃ₐ[ℚ] K) → ℚ),
      f.val = v ∘ restrictAlong j ∧ (∀ s g, v (s * g * s⁻¹) = v g) ∧
        ∃ a : ℚ, ∀ g, v g + v ((conjugation K).val * g) = a := by
  obtain ⟨K,hK,nK,gK,cK,j,u,hc,⟨a,ha⟩,he⟩ := (cmZero_iff_fromCMQuotient _).mp f.property
  choose lift hlift using restrictAlong_surjective j
  let v := f.val ∘ lift
  have hv (g : K ≃ₐ[ℚ] K) : algebraMap ℚ ℂ (v g) = u g :=
    (congrFun he (lift g)).trans (congrArg u (hlift g))
  refine ⟨K,hK,nK,gK,cK,j,v,?_,?_,v 1 + v ((conjugation K).val * 1),?_⟩
  · exact funext fun g => (algebraMap ℚ ℂ).injective
      ((congrFun he g).trans (hv (restrictAlong j g)).symm)
  · intro s g
    apply (algebraMap ℚ ℂ).injective
    rw [hv,hv,hc]
  · intro g
    apply (algebraMap ℚ ℂ).injective
    rw [map_add,map_add,hv,hv,hv,hv,ha,ha]

end Colmez
