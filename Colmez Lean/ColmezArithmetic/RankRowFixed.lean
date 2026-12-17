import ColmezArithmetic.RankRowLevel
import ColmezArithmetic.RankRegroupAction

/-!
# Invariance of the compact sum at the integrated levels

The lower action fixes each compact principal coset. The last
coordinate is the identity because the grading ends just before
the terminal row. Equivariance of the local evaluation transfers
this invariance to the paired upper tensor.
-/
noncomputable section
open New New.Exchange New.Seesaw New.Space New.Grading NumberField SharedLean.CM
open scoped Classical
namespace Colmez.ChosenBottom.Stage.GradedRow
open Scales RankChain RankFilling Colmez.Seesaw

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    {s : a.Stage x} {hx : 8 ≤ x} {l : s.Levels} {hc : D x * A x = T x}
    [WeilData s.L] (G : s.GradedRow hx l hc)
    (h : a.FillingRoom x) (b : ∀ i, LevelElement s hx l hc i)

def lowerMove (i : ℕ) : Gf s.L (G.analytic.Y i) :=
  if hi : i ≤ G.analytic.len then
    (G.analytic.grading i hi).inclXFin (Relabel.finitePart (s.rowCompact hx i).symm (b i).val)
  else 1

def lowerAction (i : ℕ) : Module.End ℂ (G.LowerData i) :=
  liftWeilFin (pointChar (s := s) (hx := hx) (l := l) (hc := hc) i)
    (G.lowerMove b i,G.lowerMove b (i+1))

include h in
set_option maxHeartbeats 900000 in
theorem lowerMove_classes (u : G.ResidueTuples) :
    rowClasses G.analytic G.levelsAt (fun i ↦ G.lowerMove b i * (G.representatives u i).val) =
      G.classes u := by
  funext i
  have hp : G.lowerMove b i ∈ (s.characters hx l hc).𝔪.levelOfSubgroup ⊥ := by
    unfold lowerMove
    split
    · exact G.incl_principal h i _ _
    · exact one_mem _
  obtain ⟨k,hk,he⟩ := hp
  change k.val = G.lowerMove b i at he
  change (s.characters hx l hc).𝔪.reductionGL k = 1 at hk
  unfold rowClasses
  dsimp only
  rw [← he]
  exact (principal_iff (s.characters hx l hc).𝔪 (k * G.representatives u i)
    (G.representatives u i)).mpr (by rw [map_mul,hk,one_mul])

include h in
set_option maxHeartbeats 1100000 in
theorem movedPoint_compact (u : G.ResidueTuples) (i : ℕ) :
    G.lowerAction b i (G.movedPoint (G.classes u) i) = G.movedPoint (G.classes u) i := by
  let y := fun i ↦ (G.representatives u i).val
  let z := fun i ↦ G.lowerMove b i * y i
  have he : (G.lowerMove b i,G.lowerMove b (i+1)) *
      (y i, if i+1 ≤ G.analytic.len then y (i+1) else 1) =
      (z i, if i+1 ≤ G.analytic.len then z (i+1) else 1) := by
    split
    · rfl
    · rename_i hi
      simp [lowerMove,hi,z]
  refine Eq.trans ?_ (congrArg (fun v ↦ G.movedPoint v i) (G.lowerMove_classes h b u))
  unfold lowerAction classes
  rw [G.movedPoint_apply y i, G.movedPoint_apply z i, ← mul_apply_eq_comp, ← map_mul, he]

variable (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ) (ev : G.Evaluation)

abbrev upperAction (i : ℕ) : Module.End ℂ (s.EdgeData i) :=
  (s.upperEdge hx l hc M B g σ₀ i).ω ((b i).val,(b (i+1)).val)

def LevelEquivariant : Prop :=
  ∀ b : ∀ i, LevelElement s hx l hc i, (∀ i ≥ (s.diagram hx).m, b i = 1) →
    ∀ j < m x / 2, ∀ (Φ : G.LowerData (2*j)) (Ψ : G.LowerData (2*j+1)),
      ev j (arrowProduct (G.lowerAction b (2*j) Φ).val (G.lowerAction b (2*j+1) Ψ).val) =
        TensorProduct.map (upperAction b M B g σ₀ (2*j)) (upperAction b M B g σ₀ (2*j+1))
          (ev j (arrowProduct Φ.val Ψ.val))

include h in
set_option maxHeartbeats 1400000 in
theorem fixed_of_equivariant (he : G.LevelEquivariant M B g σ₀ ev) :
    LiftSum.Fixed (s.upperEdge hx l hc M B g σ₀) (G.tensorSum (G.pairTensor (G.evaluated ev))) := by
  intro b hb
  rw [G.pair_sum,map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ regroup_fixed (S := s.EdgeData)
    (fun z ↦ G.evaluated ev (G.classes z)) _ u (upperAction b M B g σ₀) ?_
  intro j hj
  have he' := he b hb j hj (G.movedPoint (G.classes u) (2*j)) (G.movedPoint (G.classes u) (2*j+1))
  rw [G.movedPoint_compact h b u, G.movedPoint_compact h b u] at he'
  exact he'.symm

end Colmez.ChosenBottom.Stage.GradedRow
