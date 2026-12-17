import ColmezArithmetic.RankFillingCoordinates
import ColmezArithmetic.RankFillingBlocks
import Lib.Adelic.AutomorphicForms.HeckeEigenforms

/-!
# Schur coordinates for the marked source

Adapted from Axiom Math, `New/Spanning/Unfolding/PoincareSeries.lean`,
lines 994–1065 at revision c578e9b1 under Apache 2.0.
See `third_party/erh-totally-real`. The change of coordinates only
uses the local discrete-series types and freeness of the source
level. No global Poincaré-series comparison is required.
-/
noncomputable section
open New New.Filling NumberField Matrix Equiv SharedLean.CM

namespace Colmez.RankFilling
variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] (S : Filling E 𝔰)
    {ε : 𝔰.BesselIndex → ℤˣ} (l : InfinitePlace E → HCParam ε)
    (kw : InfinitePlace E → ℕ → ℕ) [DiscreteSeries.UnitarySignFrame 𝔰 ε]
    (h : ∀ v, IsDiscreteSeriesBessel (S.besselSystem v) (l v) (kw v))

include h in
lemma exists_schur_coords :
    ∃ A : (WeylIndex 𝔰.κ kw → ℂ) ≃ₗ[ℂ] (S.BesselCoord → ℂ),
      ∀ (g : NumberField.InfinitePlace E → U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (x : WeylIndex 𝔰.κ kw → ℂ),
        A x ᵥ* kroneckerPi (fun v : NumberField.InfinitePlace E ↦
            ((S.besselSystem v).rep (g v) :
              Matrix (S.besselSystem v).Index (S.besselSystem v).Index ℂ)) =
          A (schur kw (fun v : NumberField.InfinitePlace E ↦ (g v : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ) *ᵥ x) := by
  -- Multiply on the right by the Kronecker product `M` over the infinite places of the local
  -- matrices `A v`, with inverses `A' v`, that `IsDiscreteSeriesBessel.exists_conj_rep_eq_schur`
  -- gives.
  let I (v : NumberField.InfinitePlace E) : Type := WeylIndex 𝔰.κ fun _ : Unit ↦ kw v
  have h_local (v : NumberField.InfinitePlace E) :
      ∃ (A : Matrix (I v) (S.besselSystem v).Index ℂ)
        (A' : Matrix (S.besselSystem v).Index (I v) ℂ),
        A * A' = 1 ∧ A' * A = 1 ∧ ∀ g : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
          A * ((S.besselSystem v).rep g).val =
            (schur (fun _ ↦ kw v) fun _ : Unit ↦ (g : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ)ᵀ * A :=
    (h v).exists_conj_rep_eq_schur
  choose A A' hAA' hA'A hA using h_local
  -- `e` reads a global index as a tuple of local indices.
  let e : WeylIndex 𝔰.κ kw ≃ ∀ v, I v := (funUnique Unit (WeylIndex 𝔰.κ kw)).symm.trans (piComm _)
  let M : Matrix (WeylIndex 𝔰.κ kw) S.BesselCoord ℂ := (kroneckerPi A).submatrix e id
  have h_schur (g : NumberField.InfinitePlace E → U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
      (schur kw fun v ↦ (g v : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ)ᵀ =
        (kroneckerPi fun v ↦
          (schur (fun _ ↦ kw v) fun _ : Unit ↦ (g v : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ)ᵀ).submatrix e e := by
    ext i j
    rw [transpose_apply, schur_apply_eq_prod .refl]
    rfl
  have h_law (g : NumberField.InfinitePlace E → U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
      M * kroneckerPi (fun v ↦ ((S.besselSystem v).rep (g v)).val) =
        (schur kw fun v ↦ (g v : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ)ᵀ * M := by
    rw [h_schur, submatrix_mul_equiv, ← kroneckerPi_mul]
    simp only [← hA, kroneckerPi_mul]
    rfl
  refine ⟨toLinearEquivRight'OfInv (M := (kroneckerPi A').submatrix id e) (M' := M)
    (by simp [M, ← coe_refl, ← kroneckerPi_mul, hA'A])
    (by simp [M, ← coe_refl, ← kroneckerPi_mul, hAA']), fun g x ↦ ?_⟩
  change x ᵥ* M ᵥ* kroneckerPi (fun v ↦ ((S.besselSystem v).rep (g v)).val) =
    (schur kw (fun v ↦ (g v : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ) *ᵥ x) ᵥ* M
  rw [vecMul_vecMul, h_law, ← vecMul_vecMul, vecMul_transpose]

def schurCoords : (WeylIndex 𝔰.κ kw → ℂ) ≃ₗ[ℂ] (S.BesselCoord → ℂ) :=
  (exists_schur_coords S l kw h).choose

lemma schurCoords_vecMul
    (g : NumberField.InfinitePlace E → U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (x : WeylIndex 𝔰.κ kw → ℂ) :
    schurCoords S l kw h x ᵥ* kroneckerPi (fun v : NumberField.InfinitePlace E ↦
        ((S.besselSystem v).rep (g v) : Matrix (S.besselSystem v).Index (S.besselSystem v).Index ℂ))
          =
      schurCoords S l kw h
        (schur kw (fun v : NumberField.InfinitePlace E ↦ (g v : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ) *ᵥ x) :=
  (exists_schur_coords S l kw h).choose_spec g x

def freeCoords :
    levelSpace (algFormRep kw 0) S.sourceLevel ≃ₗ[ℂ] EuclideanSpace ℂ (S.Classes × S.BesselCoord) :=
  -- Evaluate at the class representatives, change coordinates in each class, then uncurry.
  freeLevelEquiv (stdSpace E 𝔰.κ).embFin (Space.weightRep kw 0 (stdSpace E 𝔰.κ)) 1
    S.classAut_eq_bot Quot.out_eq ≪≫ₗ LinearEquiv.piCongrRight
    (fun _ ↦ schurCoords S l kw h) ≪≫ₗ LinearEquiv.symm
      (WithLp.linearEquiv .. ≪≫ₗ LinearEquiv.curry ..)

end Colmez.RankFilling

open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales RankFilling
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (h : a.FillingRoom x) [WeilData s.L] (Y : s.Lower) (F : s.InitialGrading l Y)
    (B : InfinitePlace s.L → BesselSystem (s.initialShape hx) (b a.Q x : ℝ) s.f)

def fillingCoords (hB : s.RealType hx l Y F B) :
    s.Source hx l hc ≃ₗ[ℂ] Coordinates (s.fillingData hx l hc h B) :=
  letI := s.fillingFrame hx l Y F
  freeCoords (s.fillingData hx l hc h B) (s.fillingParam hx l Y F) (s.diagram hx).input hB

end Colmez.ChosenBottom.Stage
