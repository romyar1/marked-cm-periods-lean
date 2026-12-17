import ColmezArithmetic.SeparationWeilBaseFrame
import ColmezArithmetic.SeparationWeilBaseDivision
import ColmezArithmetic.StageRigidOpen

/-!
# Principal frames from an unprincipalized model

The input is a polarized line and the division markings before any
principalization. For any larger field on which the trace-one direct
image becomes free, construct the signed frame, archimedean transports,
and a chart containing the entire integral zero section.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField SharedLean.CM CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Vacuum Vacuum.IntegralSection Vacuum.Poincare
variable {E K T : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ} {s : a.Stage x}
    {M : MarkedSplitting ω j τ s.field}
    {B : CMModel (ω.comp M.ι) (s.field.induce S)} {g : B.Fock}
    [W : WeilData s.L] {h : B.Eigenchart}
    [Field T] [NumberField T] (κ : B.L →ₐ[ℚ] T) (σ : T →+* ℂ)
    {J : Type} {N : LineBundle B.C.A.left J} {k : J}
    (Q : s.FinitePolarization M B g (σ.comp κ.toRingHom) h N k)
    (marked : ∀ y, (σ.comp κ.toRingHom) (B.φ y) = (ω.comp M.ι) y)
    (division : ∀ ρ, s.DivisionMarking M B g (σ.comp κ.toRingHom) h ρ)

local notation "A₁" => B.extend κ
local notation "g₁" => B.extendFock κ g
local notation "h₁" => B.extend_eigen κ h
local notation "D" => s.thetaLine M B (associated N)

include Q marked division in
set_option maxHeartbeats 3400000 in
theorem FinitePolarization.realized
    (b : Module.Basis Unit (𝓞 T) ((SectionLine.baseLine (D) κ).H0 (𝓞 T))) :
    ∃ P : s.PrincipalFrames M A₁ g₁ σ h₁, P.RigidOpen := by
  let : Algebra B.L T := κ.toAlgebra
  let : ModuleObj (𝓞 s.L) B.C.A := B.isogeny.action
  let : ModuleObj (𝓞 s.L) (B.C.extend T).A := (A₁).isogeny.action
  let L := B.C.extendLine T (D)
  let H := ofBasis L b
  have hc := isGroupBaseChange_counit (O := 𝓞 s.L) (A := B.C.A) (intBase B.L T)
  have pol : H.Polarized (B := B.C.extend T) σ s.L :=
    (@Poincare.FiniteMarking.polarized_over s.L s.fieldL s.typeL W B.L T _ _ _ _
      κ.toAlgebra B.n B.C σ B.isogeny.action (A₁).isogeny.action)
      (U := B.exponential h (σ.comp κ.toRingHom)) Q (origin_axis marked) hc b
  have hn : Nonempty (s.OriginFrame M A₁ g₁ σ h₁ H (squareIndex k)) :=
    (@Poincare.FiniteMarking.signed_over s.L s.fieldL s.typeL W B.L T _ _ _ _
      κ.toAlgebra B.n B.C σ B.isogeny.action (A₁).isogeny.action)
      (U := B.exponential h (σ.comp κ.toRingHom)) ((A₁).exponential h₁ σ)
      Q (origin_axis marked) (B.extend_exp_lattice κ h σ) (B.extend_exp_point κ h σ) b
  obtain ⟨R⟩ := hn
  have hmark : ∀ y, σ ((A₁).φ y) = (ω.comp M.ι) y := marked
  let tr (ρ : ℂ ≃+* ℂ) : s.LineTransport M A₁ g₁ σ h₁ R ρ :=
    (((division ρ).extend κ σ).tateMarking R hmark).canonicalTransport R hmark pol
  refine ⟨⟨hmark,_,L,b,pol,squareIndex k,R,tr⟩,?_⟩
  exact (@Poincare.FiniteMarking.rigid_over s.L s.fieldL s.typeL W B.L T _ _ _ _
      κ.toAlgebra B.n B.C σ B.isogeny.action (A₁).isogeny.action)
    (U := B.exponential h (σ.comp κ.toRingHom)) Q hc

section
variable {σ₀ : B.L →+* ℂ}
    {J' : Type} [Finite J'] {A : LineBundle (Refinement.fibre σ₀ B.C.A).left J'}
    (Q₀ : s.FinitePolarization M B g σ₀ h N k)
    (hm : ∀ y, σ₀ (B.φ y) = (ω.comp M.ι) y)
    (hd : ∀ ρ, s.DivisionMarking M B g σ₀ h ρ)
    (emb : A.IsProjEmbedding (Refinement.fibre σ₀ B.C.A).hom)
    (aux : A.picClass.ParallelogramLaw)

include Q₀ hm hd emb aux in
set_option maxHeartbeats 2300000 in
theorem FinitePolarization.exists_principal (H : IntermediateField ℚ ℂ) [NumberField H] :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (_ : IsGalois ℚ F)
      (e : B.L →ₐ[ℚ] F) (P : s.PrincipalFrames M (B.extend e) (B.extendFock e g)
        F.val.toRingHom (B.extend_eigen e h)),
      H ≤ F ∧ (∀ y, (e y : ℂ) = σ₀ y) ∧ P.RigidOpen := by
  obtain ⟨F,hF,hG,e,hH,he,hb⟩ :=
    FinitePolarization.principal_extension Q₀ hm emb aux H
  have he' : F.val.toRingHom.comp e.toRingHom = σ₀ := RingHom.ext he
  subst σ₀
  obtain ⟨b,_⟩ := hb F (AlgHom.id ℚ F)
  obtain ⟨P,hP⟩ := FinitePolarization.realized e F.val.toRingHom Q₀ hm hd b
  exact ⟨F,hF,hG,e,P,hH,he,hP⟩

end
end Colmez.ChosenBottom.Stage
