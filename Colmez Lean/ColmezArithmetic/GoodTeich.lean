import ColmezArithmetic.GoodDistinct
import ColmezArithmetic.GoodCanonicalRows

/-!
# A primitive residue unit on the marked Lie axes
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
open Local.Good MvPowerSeries

variable {I : Type} [Fintype I] (e : I ≃ InfinitePlace s.L) (i : I)

omit [IsGalois ℚ K] in
theorem row_unique {q : I} {t r : Fin (s.rowHeight M B p ι e i)}
    (ht : q ∈ s.frobeniusRow M B p ι e i t.val)
    (hr : q ∈ s.frobeniusRow M B p ι e i r.val) : t = r :=
  Fin.ext (residueFiber_injective p (s.restricted M B p ι) (s.label M (e i))
    (s.label M (e q)) t.isLt r.isLt (mem_filter.mp ht).2 (mem_filter.mp hr).2)

/-- The image of a primitive residue unit on this local factor,
extended by the zero idempotent on the other factors. -/
def rowUnit (ζ : ℂ_[p.val]) (q : I) : ℂ_[p.val] :=
  if h : ∃ t : Fin (s.rowHeight M B p ι e i), q ∈ s.frobeniusRow M B p ι e i t.val
  then ζ ^ (p.val ^ h.choose.val) else 0

omit [IsGalois ℚ K] in
theorem rowUnit_value (ζ : ℂ_[p.val]) (t : Fin (s.rowHeight M B p ι e i))
    (q : I) (hq : q ∈ s.frobeniusRow M B p ι e i t.val) :
    s.rowUnit M B p ι e i ζ q = ζ ^ (p.val ^ t.val) := by
  have h : ∃ r : Fin (s.rowHeight M B p ι e i),
      q ∈ s.frobeniusRow M B p ι e i r.val := ⟨t,hq⟩
  rw [rowUnit,dite_eq_left h,s.row_unique M B p ι e i h.choose_spec hq]

omit [IsGalois ℚ K] [Fintype I] in
theorem unit_order_pos : 0 < p.val ^ s.rowHeight M B p ι e i - 1 :=
  Nat.sub_pos_of_lt (one_lt_pow₀ p.property.one_lt (s.rowHeight_pos M B p ι e i).ne')

omit [IsGalois ℚ K] [Fintype I] in
theorem exists_row_root : ∃ ζ : ℂ_[p.val],
    IsPrimitiveRoot ζ (p.val ^ s.rowHeight M B p ι e i - 1) := by
  have : NeZero (p.val ^ s.rowHeight M B p ι e i - 1) :=
    ⟨(s.unit_order_pos M B p ι e i).ne'⟩
  exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot _ _

omit [IsGalois ℚ K] in
theorem rowUnit_support {ζ : ℂ_[p.val]}
    (hζ : IsPrimitiveRoot ζ (p.val ^ s.rowHeight M B p ι e i - 1))
    {D : s.RowCoordinates M B p ι e i → MvPowerSeries I ℂ_[p.val]}
    (hU : ∀ x, rescale (s.rowUnit M B p ι e i ζ) (D x) =
      C (rowAction (s.rowSize M B p ι e i) ζ x) * D x)
    (x : s.RowCoordinates M B p ι e i) (q : I)
    (hq : coeff (Finsupp.single q 1) (D x) ≠ 0) :
    ∃ t : Fin (s.rowHeight M B p ι e i), q ∈ s.frobeniusRow M B p ι e i t.val := by
  by_contra hn
  have h₀ : s.rowUnit M B p ι e i ζ q = 0 := by rw [rowUnit,dite_eq_right hn]
  have he := congrArg (coeff (Finsupp.single q 1)) (hU x)
  rw [coeff_rescale,Finsupp.prod_single_index
    (h := fun j n => s.rowUnit M B p ι e i ζ j ^ n) (pow_zero _),pow_one,h₀,zero_mul,
    coeff_C_mul,rowAction] at he
  exact mul_ne_zero (pow_ne_zero _ (hζ.isUnit (s.unit_order_pos M B p ι e i).ne').ne_zero) hq he.symm
end Colmez.ChosenBottom.Stage
