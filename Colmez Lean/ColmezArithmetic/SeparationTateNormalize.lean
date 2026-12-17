import ColmezArithmetic.SeparationTateMinimal
import ColmezArithmetic.SeparationTateScale

/-!
# Normalized polarized Tate coordinates

One may choose the coordinates before choosing the archimedean
directions of the conjugate chart. Only this choice needs to enter
the comparison of expansions.
-/
noncomputable section
open New NumberField
open scoped Classical
namespace Colmez.Vacuum.Tate
variable {F E : Type} [Field F] [CMType F] [Field E] [CMType E]
    [W : WeilData E] [Algebra F E] {σ : ℂ ≃+* ℂ} (T : Tate E σ)

theorem exists_minimal {x : BottomFactor F} (ht : T.t = algebraMap F E x.t) :
    ∃ (S : Tate E σ) (y : BottomFactor F), T.Rescaled F S ∧ y.Minimal ∧
      S.t = algebraMap F E y.t := by
  obtain ⟨y,z,hy,hz,he⟩ := x.exists_minimal
  obtain ⟨S,hs,ht'⟩ := T.rescale ht hz he
  exact ⟨S,y,hs,hy,ht'⟩

end Colmez.Vacuum.Tate
