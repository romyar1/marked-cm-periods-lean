import ColmezArithmetic.ExtensionBaseDual
import ColmezArithmetic.SeparationModelPairing

/-!
# One CM abelian scheme with a projective fibre

The diagonal algebraic action in a Lie chart determines the
exponential action at all embeddings. The period matrix is normalized
to the identity separately in each fibre.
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

namespace CMExponential

omit [ModuleObj (𝓞 E) A] in
set_option maxHeartbeats 1200000 in
theorem Projective.change_place (h : Projective (fibre σ₀ A)) (σ : L →+* ℂ) :
    Projective (fibre σ A) := by
  obtain ⟨J,_,N,hn,hp⟩ := h
  obtain ⟨s,hs⟩ := New.exists_ringEquiv_extend rfl σ₀ σ σ₀.injective σ.injective
  let p := isGroupBaseChange_counit (O := ℤ) (A := A) (complexBase σ₀)
  let q := isGroupBaseChange_counit (O := ℤ) (A := A) (complexBase σ)
  have hscomp : specMap s.toRingHom ≫ complexBase σ₀ = complexBase σ := by
    simp only [complexBase,← Spec.map_comp,← ofHom_comp]
    congr 2
    exact RingHom.ext fun _ => hs _
  obtain ⟨j,hj,_⟩ := ERH.VacuumDescent.CubicalFibreModel.exists_baseChange_factor
    (specMap s.toRingHom) (complexBase σ₀) hscomp p q
  exact ⟨J,inferInstance,N.pull j.left,hn.of_isPullback hj.isPullback,
    by rw [← Pic.pull_picClass]; exact Vacuum.Change.symmetric hj hp⟩

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 1800000 in
theorem uniform_of_chart {V : A.left.Opens} {z : Fin n → Γ(A.left,V)}
    (hz : IsLieChart A (genericBase L) V z (fun a : 𝓞 E => Matrix.diagonal fun i => e i a))
    (sm : SmoothOfRelativeDimension n A.hom)
    (hA : Projective (fibre σ₀ A)) (σ : L →+* ℂ) :
    ∃ Λ : Submodule ℤ (Fin n → ℂ), Nonempty (CMExponential A e σ Λ) := by
  obtain ⟨J,_,N,hn,_⟩ := hA
  obtain ⟨s,hs⟩ := New.exists_ringEquiv_extend rfl σ₀ σ σ₀.injective σ.injective
  obtain ⟨u⟩ := uniform_at sm hn σ s hs
  have h := PrimitiveEigen.integer_chart (e := e) hz
  let q := isGroupBaseChange_counit (O := 𝓞 E) (A := A) (complexBase σ)
  have data :=
    letI : ModuleObj ℤ A := New.instModuleObjInt
    letI : ModuleObj ℤ (fibre σ A) := New.instModuleObjInt
    exists_uniformisation_periodMatrix_one h q.toInt u
  obtain ⟨v,κ,_,hv⟩ := data
  obtain ⟨W,_⟩ := of_uniform_period (v := v) hz hv rfl (by simp) (fun _ => by simp)
  exact ⟨v.lattice,⟨W⟩⟩

end CMExponential
end Colmez
