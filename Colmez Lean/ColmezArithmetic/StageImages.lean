import ColmezArithmetic.StageSums
import ColmezArithmetic.StageDirect
import ColmezArithmetic.LocalColumns

/-!
# From upper images to the simultaneous determinant system

The input consists of functions on the terminal adelic group. Evaluation
points, the tensor embedding, all size estimates and the two clearing
matrices are constructed after the images have been fixed.
-/
noncomputable section
open New NumberField SharedLean.CM Finset Real Matrix Module
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (d : s.LevelsData l) (b₀ : s.Branch hx l)
    (M : MarkedSplitting ω j τ s.field) (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (g : B.Fock) (A : CMModel (ω.comp j) S) (D : Budget a)

/-- Raw rank, a common family of rational images, and the three
local descriptions of that same family. The last two can change
representatives simultaneously for the two conjugate embeddings. -/
structure Images where
  [normal : IsGalois ℚ B.L]
  σ₀ : B.L →+* ℂ
  r : ℕ
  y : Fin r → s.Points → s.Output hx → B.L
  independent : LinearIndependent ℂ (fun i p => σ₀ ∘ y i p)
  rank : s.fractionKept l * s.dimension hx l d ≤ (r : ℝ)
  upper : r ≤ finrank ℂ (s.sourceSpace hx l d)
  vacuum : (B.L →+* ℂ) → ℝ
  mean : s.ControlledMean M B vacuum
  arch : ∀ σ i, Nonempty (s.ClassSum hx l d b₀ M B g A D vacuum y σ i)
  finite : ∀ P : Finset s.Points, Fintype.card (↥P) ≤ r →
    s.LocalRepresentatives M B l D (s.tensor hx P) (evaluationMatrix y P) σ₀
  direct : ∀ P : Finset s.Points, Fintype.card (↥P) ≤ r →
    Nonempty (s.DirectData hx l d (conjugateAt σ₀) (tensorGram B.L (s.tensor hx P))
      (evaluationMatrix y P))

set_option maxHeartbeats 800000 in
theorem columns_of_images (w : s.Images hx l d b₀ M B g A D)
    (hb : s.ClassBound hx l d b₀) (hr : LocalRange a.Q x) (hf : 1 / 2 ≤ s.fractionKept l)
    (hd : s.SmallDiagram hx l D)
    (hs : |s.sourceCost| ≤ D.C * (s.f * (Scales.a a.Q x : ℝ) * log x))
    (he : s.SmallEdges hx l M B g A D (s.primitiveProfile M B w.vacuum)) :
    Nonempty (s.Columns hx l M B g A D) := by
  let := w.normal
  obtain ⟨P, hp, hinj⟩ := s.separating_points hx M B w.y w.σ₀ w.independent
  obtain ⟨hpos, henough⟩ := s.enough_columns hx l d hf w.rank
  obtain ⟨hw⟩ := w.direct P hp
  refine ⟨{
    J := ↥P × s.Output hx
    I := ↥P × Arch.Fill (EndRows x) (s.diagram hx).output
    T := s.tensor hx P
    embedding := Arch.stack_injective _ _ _
    r := w.r
    V := evaluationMatrix w.y P
    σ₀ := w.σ₀
    positive := hpos
    independent := hinj
    sourceDim := s.dimension hx l d
    enough := henough
    localColumns := s.localColumns_of_expansions M B l D _ _ _ hr (w.finite P hp)
    terminal := s.direct_clearing hx l d _ _ _ D hr.count hw
    profile := s.primitiveProfile M B w.vacuum
    diagram := hd
    edges := he
    source := hs
    expansion := ?_ }⟩
  intro σ i
  exact s.stack_expansion hx l d b₀ M B g A D w.vacuum w.y hr.count hb P
    (hp.trans w.upper) σ i (w.arch σ i).some

end Colmez.ChosenBottom.Stage
