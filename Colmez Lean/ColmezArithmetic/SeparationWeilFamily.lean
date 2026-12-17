import ColmezArithmetic.SeparationWeilPreparedFamily
import ColmezArithmetic.SeparationWeilPreparedPoint

/-!
# One family for both the marked fibre and its conjugates

The projective system on the chosen fibre has a positive integral
multiple of the original Picard class. Both initial point maps come
from the original exponential and the conjugacy comparisons refer
to this very projective system.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open SharedLean.CM
open scoped Classical
namespace Colmez
open Vacuum.Refinement ERH.VacuumDescent.CubicalFibreModel
namespace PairedModel.Preparation
variable {E K : Type} [Field E] [CMType E] [WeilData E] [Field K] [NumberField K]
    {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E} (P : Preparation η S)
local notation "t₀" => P.T.val.toRingHom

set_option synthInstance.maxHeartbeats 350000 in
set_option maxHeartbeats 3100000 in
structure Family where
  J : Type
  [finiteJ : Finite J]
  N : LineBundle (Vacuum.Refinement.fibre t₀ P.A).left J
  emb : N.IsProjEmbedding (Vacuum.Refinement.fibre t₀ P.A).hom
  par : N.picClass.ParallelogramLaw
  d : ℕ
  pos : 0 < d
  cls : letI := P.actionQ; letI := P.actionA; N.picClass = d • (P.fibre.M.pull (projection t₀ P.A).left).picClass
  aut : (P.T →+* ℂ) → ℂ ≃+* ℂ
  compatible : ∀ σ x, aut σ (t₀ x) = σ x
  D : letI := P.actionA
    Data η S P.ψ P.A
  chart : letI := P.actionA
    D.chart = P.P
  first : letI := P.actionA
    (D.first t₀).u = P.U.u
  second : letI := P.actionA
    (D.second t₀).u = P.U.u
  conjugate : letI := P.actionA
    ∀ σ, σ ≠ t₀ →
    letI : ModuleObj ℤ (Vacuum.Refinement.fibre t₀ P.A) := New.instModuleObjInt
    letI : ModuleObj ℤ (Vacuum.Refinement.fibre σ P.A) := New.instModuleObjInt
    IsConjDualPair (σ₀ := P.T.val.toRingHom.comp (algebraMap (𝓞 P.T) P.T))
    (σ := σ.comp (algebraMap (𝓞 P.T) P.T)) (aut σ) N
    (projection t₀ P.A) (projection t₀ P.A) (projection σ P.A) (projection σ P.A)
    P.U.uniform P.U.uniform (D.first σ).uniform (D.second σ).uniform

attribute [instance] Family.finiteJ

set_option synthInstance.maxHeartbeats 350000 in
set_option maxHeartbeats 3000000 in
theorem family_of_projectivePower [IsGalois ℚ K] (ρ : E →ₐ[ℚ] K)
    {J : Type} [Finite J] {N : LineBundle (Vacuum.Refinement.fibre t₀ P.A).left J}
    (hn : N.IsProjEmbedding (Vacuum.Refinement.fibre t₀ P.A).hom)
    (hp : N.picClass.ParallelogramLaw)
    {d : ℕ} (hd : 0 < d)
    (he : letI := P.actionQ; letI := P.actionA; N.picClass = d • (P.fibre.M.pull (projection t₀ P.A).left).picClass) :
    Nonempty P.Family := by
  let := P.actionQ
  let := P.actionA
  choose a ha using fun σ : P.T →+* ℂ =>
    New.exists_ringEquiv_extend rfl t₀ σ P.T.val.toRingHom.injective σ.injective
  obtain ⟨D,hC,hU,hV,hconj⟩ := P.exists_data ρ hn hp a ha
  exact ⟨⟨J,N,hn,hp,d,hd,he,a,ha,D,hC,hU,hV,hconj⟩⟩

end PairedModel.Preparation

namespace ChosenBottom.Stage
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ} (s : a.Stage x)
    (M : MarkedSplitting ω j τ s.field) [WeilData s.L]
    (P : s.WeilPrepared M) (F : P.Family)

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 1900000 in
theorem family_projection :
    letI := PairedModel.Preparation.actionQ P
    letI := PairedModel.Preparation.actionA P
    ∀ z, atGeneric (O := ℂ) P.u.expMap z ≫ P.fibre.p.left =
      (s.firstPoint M F.D.model F.D.fock P.T.val.toRingHom F.D.eigen z).left :=
  by
    let := PairedModel.Preparation.actionQ P
    let := PairedModel.Preparation.actionA P
    exact s.prepared_projection M P F.D F.first F.second

end ChosenBottom.Stage
end Colmez
