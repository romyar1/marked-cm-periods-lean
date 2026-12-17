import ColmezArithmetic.MeasuredProjection
import ColmezArithmetic.MeasuredOrthogonal
import ColmezArithmetic.MeasuredValues

/-!
# A simultaneous pair of integral local lines on each CM model

Use one copy of the tensor algebra and its scalar dual. The two
cotangent maps have retractions up to local units, respect the two
actions, and are mutually orthogonal for the same perfect evaluation
pairing. No choice of a global trivialization is required.
-/
noncomputable section
open NumberField Module New.Colmez SharedLean.CM
open scoped Classical
namespace Colmez.CMModel
open Measured
variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
    [IsGalois ℚ K] {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E} (A : CMModel η S)

structure LocalLines (P : Ideal (𝓞 A.L)) where
  ρ : E →ₐ[ℚ] K
  F : LocalFrame (fun i => A.φ.comp (A.τ i)) A.C.lattice P
  G : LocalFrame (fun i => A.φ.comp (A.transposeLabels i)) A.D.lattice P
  change : LocalChange E A.L P

namespace LocalLines
variable {A} {P : Ideal (𝓞 A.L)} (l : A.LocalLines P)

def first : Dual (𝓞 A.L) A.C.lattice →ₗ[𝓞 A.L] Dual (𝓞 A.L) (DeRhamFiber E (𝓞 A.L)) :=
  toDual A.τ A.φ l.ρ l.F A.frame

def second : Dual (𝓞 A.L) A.D.lattice →ₗ[𝓞 A.L] DeRhamFiber E (𝓞 A.L) :=
  toOrder A.transposeLabels A.φ l.ρ l.G A.transpose_frame l.change

def Paired : Prop :=
  Function.Bijective (Dual.eval (𝓞 A.L) (DeRhamFiber E (𝓞 A.L))) ∧
  (∃ (g : Dual (𝓞 A.L) (DeRhamFiber E (𝓞 A.L)) →ₗ[𝓞 A.L] Dual (𝓞 A.L) A.C.lattice)
      (u : 𝓞 A.L), u ∉ P ∧ ∀ ξ, g (l.first ξ) = u • ξ) ∧
  (∃ (g : DeRhamFiber E (𝓞 A.L) →ₗ[𝓞 A.L] Dual (𝓞 A.L) A.D.lattice)
      (u : 𝓞 A.L), u ∉ P ∧ ∀ ξ, g (l.second ξ) = u • ξ) ∧
  (∀ (a : 𝓞 E) ξ, l.first (ξ ∘ₗ latticeAction (fun i => integralLabel (A.φ.comp (A.τ i)))
    A.C.lattice A.frame.stable a) = l.first ξ ∘ₗ deRhamAction E (𝓞 A.L) a) ∧
  (∀ (a : 𝓞 E) ξ, l.second (ξ ∘ₗ latticeAction (fun i => integralLabel (A.φ.comp (A.transposeLabels i)))
    A.D.lattice A.transpose_frame.stable a) = deRhamAction E (𝓞 A.L) a (l.second ξ)) ∧
  ∀ ξ ζ, l.first ξ (l.second ζ) = 0

theorem paired (hp : P.IsPrime) : l.Paired := by
  obtain ⟨f,hf⟩ := toDual_split A.τ A.φ l.ρ l.F A.frame A.C.fg
  obtain ⟨g,hg⟩ := toOrder_split A.transposeLabels A.φ l.ρ l.G A.transpose_frame l.change A.D.fg
  refine ⟨Module.bijective_dual_eval _ _,⟨f,l.F.s,l.F.unit,hf⟩,
    ⟨g,l.change.d * l.G.s,hp.mul_notMem l.change.unit l.G.unit,hg⟩,
    toDual_action A.τ A.φ l.ρ l.F A.frame,
    toOrder_action A.transposeLabels A.φ l.ρ l.G A.transpose_frame l.change,
    local_orthogonal A.τ A.transposeLabels A.φ l.ρ l.F l.G A.frame A.transpose_frame l.change ?_⟩
  intro i j he
  have hj : A.τ i ∈ Set.range A.transposeLabels := ⟨j,he⟩
  rw [A.transpose_range] at hj
  exact hj (A.mark i)

end LocalLines

theorem paired_local_lines (P : Ideal (𝓞 A.L)) (hp : P.IsMaximal) :
    ∃ l : A.LocalLines P, l.Paired := by
  obtain ⟨F⟩ := local_frame A.frame A.C.fg P hp
  obtain ⟨G⟩ := local_frame A.transpose_frame A.D.fg P hp
  obtain ⟨C⟩ := local_change E hp
  have hn := finrank_pos (R := ℚ) (M := E)
  have hn' : 0 < A.n := by have h := A.size; omega
  let l : A.LocalLines P := ⟨A.τ ⟨0,hn'⟩,F,G,C⟩
  exact ⟨l,l.paired hp.isPrime⟩

end Colmez.CMModel
