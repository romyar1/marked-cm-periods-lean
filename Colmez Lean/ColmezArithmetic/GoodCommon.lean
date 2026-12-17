import ColmezArithmetic.GoodMarked
import ColmezArithmetic.GoodAction
import ColmezArithmetic.GoodDisplace

/-!
# The ordinary and sharp estimates from a single smooth matrix expansion
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

attribute [local instance] smoothPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

open Local.Ordinary Local.Good MvPowerSeries

variable {I J T m n : Type} [Fintype I] [Fintype J] [Fintype T] [Fintype m] [Fintype n]
    (e : I ≃ InfinitePlace s.L) {P : Parameters I T p.val} {U : MvPowerSeries I ℂ_[p.val]}

omit [IsGalois ℚ K] in
theorem smoothFrame_change (v : J → InfinitePlace s.L) (f : I → J) (b : valRingCp p.val)
    (l : ℕ) (h : s.SmoothFrame M B p ι (v ∘ f) P U) :
    s.SmoothFrame M B p ι v (changed f b P) (Local.Good.change f b U ^ l) := by
  refine ⟨by rw [map_pow,change_origin,h.normalized,one_pow],?_,?_,?_⟩
  · obtain ⟨V,hV,hc⟩ := h.cube
    exact ⟨_,change_power f b l hV,change_cube f b l hc⟩
  · obtain ⟨V,hV,hi⟩ := h.inverse
    exact ⟨_,change_power f b l hV,change_inverse f b l hi⟩
  · intro z
    obtain ⟨V,hV,hz⟩ := h.rosati z
    exact ⟨_,change_power f b l hV,change_rosati f b l _ _ hz⟩

omit [IsGalois ℚ K] in
theorem smoothSection_of_displacement (h : s.SmoothFrame M B p ι e P U) (c : m × n)
    {V : MvPowerSeries I ℂ_[p.val]} (hv : SmoothDisplacement P U V) :
    s.SmoothSection M B p ι (fun z : I × m × n => e z.1) (injectCell c V) := by
  obtain ⟨b,l,g,hg⟩ := hv.undo c
  exact ⟨T,inferInstance,_,_,g,
    s.smoothFrame_change M B p ι (fun z : I × m × n => e z.1) (fun i => (i,c)) b l h,hg⟩

omit [IsGalois ℚ K] in
theorem smoothExpansion_of_matrix (h : s.SmoothFrame M B p ι e P U)
    {G : MvPowerSeries (I × m × n) ℂ_[p.val]} (hg : SmoothMatrix P U G) :
    s.SmoothExpansion M B p ι (fun z : I × m × n => e z.1) G := by
  obtain ⟨k,V,w,hf,hV⟩ := hg
  let b := (Fintype.equivFin (m × n)).symm
  refine ⟨k,Fintype.card (m × n),w,fun j i => injectCell (b i) (V j (b i)),?_,
    fun j i => s.smoothSection_of_displacement M B p ι e h (b i) (hV j _)⟩
  rw [hf]
  apply sum_congr rfl
  intro j _
  rw [b.prod_comp (fun c => injectCell c (V j c))]

variable [DecidableEq I] (L : Local.Family I p.val)

/-- Every good prime uses the same original frame for the two
estimates. The marked logarithm is needed only up to the prime cutoff. -/
def OriginalData : Prop :=
  ∃ (T : Type) (_ : Fintype T) (P : Parameters I T p.val) (U : MvPowerSeries I ℂ_[p.val]),
    s.SmoothFrame M B p ι e P U ∧ (∀ j, SmoothMatrix P U (L.F j)) ∧
    (p.val ≤ Y x → s.MarkedParameters M B p ι e P)

omit [IsGalois ℚ K] [DecidableEq I] in
theorem estimates_of_original (hp : ¬p.val ∣ a.Q) (h : s.OriginalData M B p ι e L) :
    s.OrdinaryData M B p ι e L ∧ (p.val ≤ Y x → s.CartierData M B p ι e L) := by
  obtain ⟨T,hT,P,U,hU,hF,hP⟩ := h
  exact ⟨fun j => s.smoothExpansion_of_matrix M B p ι e hU (hF j),
    fun hy => s.cartierData_of_marked M B p ι e L hp ⟨T,hT,P,U,hU,hF,hP hy⟩⟩
end Colmez.ChosenBottom.Stage
