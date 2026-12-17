import ColmezArithmetic.GoodResidueRows
import ColmezArithmetic.GoodResiduePeriod

/-!
# The canonical residue degree, ramification index and row lengths
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

attribute [local instance] rayPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)
open Local.Good

variable {I : Type} [Fintype I] (e : I ≃ InfinitePlace s.L) (i : I)

def rowHeight : ℕ :=
  (placeOfEmb ((s.restricted M B p ι).comp (s.label M (e i)).toRingHom)).asIdeal.inertiaDeg ℤ

def rowRamification : ℕ :=
  (placeOfEmb ((s.restricted M B p ι).comp (s.label M (e i)).toRingHom)).asIdeal.ramificationIdx ℤ

def rowSize (n : ℕ) : ℕ := (s.frobeniusRow M B p ι e i n).card

omit [IsGalois ℚ K] [Fintype I] in
theorem rowHeight_pos : 0 < s.rowHeight M B p ι e i :=
  (placeOfEmb ((s.restricted M B p ι).comp (s.label M (e i)).toRingHom)).asIdeal.inertiaDeg_pos ℤ

omit [IsGalois ℚ K] [Fintype I] in
theorem rowRamification_pos : 0 < s.rowRamification M B p ι e i :=
  (placeOfEmb ((s.restricted M B p ι).comp (s.label M (e i)).toRingHom)).asIdeal.ramificationIdx_pos ℤ

def initialRow : Fin (s.rowHeight M B p ι e i) := ⟨0,s.rowHeight_pos M B p ι e i⟩

omit [IsGalois ℚ K] in
theorem row_period (n : ℕ) :
    s.frobeniusRow M B p ι e i (n + s.rowHeight M B p ι e i) = s.frobeniusRow M B p ι e i n := by
  unfold frobeniusRow rowHeight
  simp only [residueFiber_period]

omit [IsGalois ℚ K] in
theorem row_mod (n : ℕ) :
    s.frobeniusRow M B p ι e i (n % s.rowHeight M B p ι e i) = s.frobeniusRow M B p ι e i n := by
  let f := s.frobeniusRow M B p ι e i
  let h := s.rowHeight M B p ι e i
  have hm (m : ℕ) : f (n % h + h*m) = f (n % h) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact (s.row_period M B p ι e i _).trans ih
  simpa only [Nat.mod_add_div] using (hm (n/h)).symm

omit [IsGalois ℚ K] in
theorem row_counts (n : ℕ) :
    residueMarked (s.localType M) (s.label M (e i)) p (s.restricted M B p ι) (n+1) =
      s.rowSize M B p ι e i (((s.initialRow M B p ι e i).val+n+1) % s.rowHeight M B p ι e i) := by
  change _ = (s.frobeniusRow M B p ι e i ((0+n+1) % s.rowHeight M B p ι e i)).card
  rw [zero_add,s.row_mod,s.frobeniusRow_card]

omit [IsGalois ℚ K] in
theorem own_row : i ∈ s.frobeniusRow M B p ι e i 0 := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  exact mem_filter.mpr ⟨mem_univ _,fun z => by simp⟩
end Colmez.ChosenBottom.Stage
