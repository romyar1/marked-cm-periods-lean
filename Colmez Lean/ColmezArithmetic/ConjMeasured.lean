import ColmezArithmetic.ConjUniform
import ColmezArithmetic.ConjConjugate
import ColmezArithmetic.ConjTangent
import ColmezArithmetic.ConjMetric

/-!
# The signed chart normalized with the conjugate pair of period data
-/

noncomputable section
namespace Colmez.Vacuum.IdealPeriods

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
open New.Arakelov Colmez.CMExponential Colmez.Vacuum.Refinement
attribute [local instance 2000] New.instModuleObjInt

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

variable {E K : Type} [Field E] [CMType E] [Field K] [NumberField K]
    {M : CubicalFibreModel (Spec (of (𝓞 K)))} [ModuleObj (𝓞 E) M.group]
    {ι η : K →+* ℂ} {ρ : ℂ ≃+* ℂ} {n : ℕ}
    {e : Fin n → E →ₐ[ℚ] K} {Λ Δ : Submodule ℤ (Fin n → ℂ)}
    (U : CMExponential M.group e ι Λ)
    (V : CMExponential M.group e η Δ)
    {Δ' : Submodule ℤ (Fin n → ℂ)}
    (W : CMExponential M.group e η Δ')
    [WeilData E]

/-- The exponential of the conjugate and the dual exponential determine the
normalization of the signed coordinates simultaneously. -/
theorem metric_axes (b : InfinitePlace E ≃ Fin n)
    (hb : ∀ v, ∀ a : 𝓞 E, ι (e (b v) a) = Φ v (a : E))
    (cert : UnitCertificate E) (par : M.line.picClass.ParallelogramLaw)
    (graph : (ratio M.line (characteristic E)).picClass = 0)
    (hη : ρ.toRingHom.comp ι = η)
    (native : SignedAxes M ι E (markedExpMap (M := M) (U.uniform.ofLinearEquiv (placeCoordinates b))))
    {J : Type} [Finite J] {N : LineBundle (fibre ι M.group).left J} {d : ℕ}
    (emb : N.IsProjEmbedding (fibre ι M.group).hom) (hd : 0 < d)
    (cls : N.picClass = d • (M.line.pull (projection ι M.group).left).picClass)
    (conj : IsConjDualPair (σ₀ := ι.comp (algebraMap (𝓞 K) K))
      (σ := η.comp (algebraMap (𝓞 K) K)) ρ N
      (projection ι M.group) (projection ι M.group) (projection η M.group)
      (projection η M.group) U.uniform U.uniform V.uniform W.uniform)
    {X : M.group.left.Opens} {z : Fin n → Γ(M.group.left,X)}
    {s t : Fin n → ℂ} {a a' : ℝ}
    (hv : IsPeriodDatumOn M.group z η V.u Δ (Matrix.diagonal s) a)
    (hw : IsPeriodDatumOn M.group z η W.u Δ' (Matrix.diagonal t) a')
    (hs : ∀ i, s i ≠ 0) (ht : ∀ i, t i ≠ 0) :
    ∃ (T : WeilData (Fibre E ρ)) (y : InfinitePlace E → ℂ) (hy : ∀ i, y i ≠ 0),
      (∀ i, ‖y i‖ ^ 2 = ‖s (b i)‖ * ‖t (b i)‖) ∧
      (letI := T
       SignedAxes M η (Fibre E ρ)
         (V.u.comp (Axis.linear (places E ρ).symm b hs hy).toLinearEquiv.toAddMonoidHom)) := by
  obtain ⟨T,q,p,hq,hp,H⟩ := signed_diagonal (M := M) U V b hb cert par graph hη native emb cls
  let := T
  obtain ⟨R,hR,pairing⟩ := polarized_conjugate (M := M) b p native H emb cls conj
  have point (x : Fin n → ℂ) : W.u (R x) = -(d • V.u x) := by
    rw [← W.point_fibre,← V.point_fibre,← map_nsmul,← map_neg]
    exact congrArg (Refinement.pointMap (σ := η) (A := M.group)) (hR x)
  have rel := tangent_relation hv hw hs ht R point
  let f : Fin n ≃ InfinitePlace (Fibre E ρ) × Unit :=
    (b.symm.trans (places E ρ)).trans (Equiv.prodUnique _ Unit).symm
  have hn := diagonal_norm hd f p R hs hq hp rel pairing
  let y (i : InfinitePlace E) := s (b i) / q (b i)
  have hy (i) : y i ≠ 0 := div_ne_zero (hs _) (hq _)
  refine ⟨T,y,hy,fun i => hn (b i),?_⟩
  have he : markedExpMap (M := M) (V.uniform.ofLinearEquiv p) =
      V.u.comp (Axis.linear (places E ρ).symm b hs hy).toLinearEquiv.toAddMonoidHom := by
    apply AddMonoidHom.ext
    intro x
    change markedExpMap (M := M) V.uniform (p x) =
      V.u (Axis.linear (places E ρ).symm b hs hy x)
    rw [marked_uniform]
    apply congrArg V.u
    funext k
    rw [hp,Axis.linear_apply]
    simp only [y,Equiv.apply_symm_apply,Equiv.symm_symm,div_div_cancel₀ (hs k)]
  rw [← he]
  exact H

end Colmez.Vacuum.IdealPeriods
