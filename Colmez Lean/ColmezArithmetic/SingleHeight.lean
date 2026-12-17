import ColmezArithmetic.SingleChange
import ColmezArithmetic.SingleScheme
import SharedLean.CM.CommonEmbeddings

/-!
# Independence of the CM scheme and its field of definition

The comparison first takes a compositum over the chosen splitting
field. The heights of both schemes are preserved. The two lattices at
one common embedding provide the integral isogeny after further extension.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField SharedLean.CM CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez
open Vacuum.Refinement
variable {E K L : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Field L] [NumberField L]
    {n : ℕ} {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    {e : Fin n → E →ₐ[ℚ] L} {σ₀ : L →+* ℂ}

variable {h k : ℝ}

set_option maxHeartbeats 1500000 in
theorem UniformHeight.unique (hi : Function.Injective e) (hd : 2 * n = Module.finrank ℚ E)
    (ha : UniformHeight e h) (hb : UniformHeight e k) : h = k := by
  obtain ⟨X,_,_,Λ,u,hX,rfl⟩ := ha
  obtain ⟨Y,_,_,Λ',v,hY,rfl⟩ := hb
  let σ : L →+* ℂ := Classical.choice inferInstance
  exact CMExponential.equal_height (fun τ => (u τ).some) (fun τ => (v τ).some)
    hi hd (hX σ) (hY σ)

set_option maxHeartbeats 1800000 in
theorem SchemeHeight.unique [IsCMField E] [IsGalois ℚ K]
    {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E}
    (ha : SchemeHeight η S h) (hb : SchemeHeight η S k) : h = k := by
  obtain ⟨ρ,L₁,_,_,ψ,ha⟩ := ha
  obtain ⟨_,L₂,_,_,ξ,hb⟩ := hb
  obtain ⟨F,_,i,j,hij,_⟩ := common_embeddings η ψ ξ
  have hu : UniformHeight (fun t => (i.comp ψ).comp (typeLabel η S t)) h :=
    ha.uniform.extend i
  have hv : UniformHeight (fun t => (j.comp ξ).comp (typeLabel η S t)) k :=
    hb.uniform.extend j
  rw [← hij] at hv
  exact hu.unique (label_comp_injective (typeLabel_injective η S) _) (typeDimension_eq η S ρ) hv

theorem SchemeHeight.realized [IsCMField E] [IsGalois ℚ K]
    {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E}
    (hh : SchemeHeight η S h) (ex : ∃ t, DualHeight η S t) : RealizedHeight η S h := by
  obtain ⟨t,ht⟩ := ex
  rw [hh.unique ht.scheme]
  exact DualHeight.realized η S ht

end Colmez
