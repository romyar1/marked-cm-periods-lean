import ColmezArithmetic.StageFrameCover
import ColmezArithmetic.StageCommonJets

/-!
# From extension of the rigidified frame to all nonterminal comparisons

On the enlarged model each local identity is proved with its own
choice of comparison field. The model and its marked complex fiber
are fixed before choosing the place or the comparison.
-/
noncomputable section
open New New.Space New.Gf NumberField SharedLean.CM Matrix
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales Terminal
local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (M : MarkedSplitting ω j τ s.field) (D₀ : Budget a)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [W : WeilData s.L] (σ : B.L →+* ℂ) (z : ℂ)



set_option maxHeartbeats 1200000 in
theorem jetCover_of_frames (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    (h : s.FrameCover M B g σ z) : s.JetCover hx l hc M B g σ z := by
  intro F hF hG hs hb
  obtain ⟨B',hn,e,g',σ',ι,P,hd,hP,hι,ht,hz,htrans⟩ := h F hF hG hs hb
  let V : s.FramedChart M B g σ z F :=
    ⟨B',e,g',σ',ι,hι,ht,P.coefficient,hz,P.level_one hd,htrans⟩
  refine ⟨V,fun p η => ?_⟩
  have hjet := P.common_jets p hx l hc η hj hP
  rw [ht,hz] at hjet
  exact hjet

end Colmez.ChosenBottom.Stage
