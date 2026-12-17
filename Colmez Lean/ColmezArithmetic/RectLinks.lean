import ColmezArithmetic.RectFrame

/-!
# Transport of the comparison with the distinguished fibre

Conjugate duality is a geometric condition on the complex fibres.
After extending the arithmetic models both new maps over the larger
base are determined by their projections and their structure maps.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.Limits SharedLean.CM
open ERH.VacuumDescent.CubicalFibreModel (IsConjDualPair)
open scoped Classical
namespace Colmez.Rect
attribute [local instance 2000] New.instModuleObjInt
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {n : ℕ} {C D : HodgeChart K n} {σ₀ σ : K →+* ℂ} {η₀ η : L →+* ℂ}

def Linked (P : Frame C σ₀) (Q : Frame D σ₀) {J : Type} (N : LineBundle P.X.left J)
    (R : Frame C σ) (S : Frame D σ) (s : ℂ ≃+* ℂ) : Prop :=
  IsConjDualPair (σ₀ := σ₀.comp (algebraMap (𝓞 K) K)) (σ := σ.comp (algebraMap (𝓞 K) K))
    s N P.p Q.p R.p S.p P.u Q.u R.u S.u

def Family (P : Frame C σ₀) (Q : Frame D σ₀) : Prop :=
  ∃ (J : Type) (_ : Finite J) (N : LineBundle P.X.left J),
    N.IsProjEmbedding P.X.hom ∧ N.picClass.ParallelogramLaw ∧
    ∀ (σ : K →+* ℂ) (s : ℂ ≃+* ℂ), (∀ x, s (σ₀ x) = σ x) →
      ∃ (R : Frame C σ) (S : Frame D σ), Linked P Q N R S s

variable [Algebra K L]
    {P : Frame C (η₀.comp (algebraMap K L))} {Q : Frame D (η₀.comp (algebraMap K L))}
    {R : Frame C (η.comp (algebraMap K L))} {S : Frame D (η.comp (algebraMap K L))}

theorem extend_square {s : ℂ ≃+* ℂ} (hs : ∀ x, s (η₀ x) = η x)
    {j : (Over.map (specMap s.toRingHom)).obj R.X ⟶ P.X}
    (h : j.left ≫ P.p.left = R.p.left) :
    j.left ≫ P.extend.p.left = R.extend.p.left := by
  have hs' : specMap s.toRingHom ≫ complexBase η₀ = complexBase η :=
    ModelDescent.spMap_comp_eq (show s.toRingHom.comp (η₀.comp (algebraMap (𝓞 L) L)) =
      η.comp (algebraMap (𝓞 L) L) from RingHom.ext fun x => hs _)
  apply pullback.hom_ext
  · change (j.left ≫ P.extend.p.left) ≫ (C.projection L).left =
      R.extend.p.left ≫ (C.projection L).left
    erw [Category.assoc,P.extend_left,R.extend_left,h]
  · change (j.left ≫ P.extend.p.left) ≫ (C.extend L).A.hom =
      R.extend.p.left ≫ (C.extend L).A.hom
    erw [Category.assoc,Over.w,Over.w]
    change j.left ≫ P.X.hom ≫ complexBase η₀ = R.X.hom ≫ complexBase η
    erw [← Category.assoc,Over.w]
    change (R.X.hom ≫ specMap s.toRingHom) ≫ complexBase η₀ = _
    erw [Category.assoc,hs']

theorem Linked.extend {s : ℂ ≃+* ℂ} (hs : ∀ x, s (η₀ x) = η x)
    {J : Type} {N : LineBundle P.X.left J} (h : Linked P Q N R S s) :
    Linked P.extend Q.extend N R.extend S.extend s := by
  obtain ⟨j,k,hj,hk,h₁,h₂,h₃⟩ := h
  exact ⟨j,k,hj,hk,extend_square (P := P) (R := R) hs h₁,
    extend_square (P := Q) (R := S) hs h₂,h₃⟩

theorem Family.extend (h : Family P Q) : Family P.extend Q.extend := by
  obtain ⟨J,hJ,N,hn,hp,hc⟩ := h
  refine ⟨J,hJ,N,hn,hp,fun σ s hs => ?_⟩
  obtain ⟨R,S,hRS⟩ := hc (σ.comp (algebraMap K L)) s (fun x => hs _)
  exact ⟨R.extend,S.extend,hRS.extend hs⟩

end Colmez.Rect
