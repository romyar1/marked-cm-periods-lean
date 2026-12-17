import ColmezArithmetic.SeesawRow
import ColmezArithmetic.SeesawScalars
import Colmez.SeesawPairs
import New.UpperBound.Seesaw.Sandwich

/-!
# Support for the untwisted analytic row

We separate the local frequency inclusion for one nonzero constant term
from the induction on the number of lifts. Once that inclusion is given,
the graded basis with defect gives one lattice bound. Failure of the other
forces a split, which is ruled out on the simultaneous trace kernel.
The Bessel orbit then meets the integral compact by the empty-place
representative calculation.
-/

noncomputable section

open New New.Seesaw New.Grading New.Space Function MeasureTheory Valued
open scoped Pointwise
open Colmez.TraceKernel

namespace Colmez.Seesaw

variable {E : Type} [Field E] [CMType E] [WeilData E] (R : AnalyticRow E)

/-- The one-step inclusion on the string that results from the local
frequency computation. It is stated for the original, unmoved datum. -/
def AnalyticRow.FrequencyBound (a : (𝔸f E)ˣ) : Prop :=
  ∀ (k : ℕ) (hk : k+1 ≤ R.len) (g : G E (R.signs k)) (h : G E (R.signs (k+1))),
    let Y := R.grading k (Nat.le_of_succ_le hk)
    let Y' := R.grading (k+1) hk
    Y.constTermAtStringMap Y' (R.char k) (R.datum k) g h ≠ 0 →
    ∀ r ∈ Y.besselFin, Y.IsGraded ((R.space k).lattice (r * g.2)) →
    ∀ t ∈ Y'.besselFin, Y'.IsGraded ((R.space (k+1)).lattice (t * h.2)) →
      (a⁻¹).val • (Y.latticePlus (r * g.2)).map
        ((Y.stringMapFin Y').restrictScalars (Ô E)) ≤ Y'.latticeMinus (t * h.2)

/-- Split vanishing is required for all preceding finite and real
arguments. It cannot depend on an integral representative of the orbit. -/
def AnalyticRow.VanishesAtSplit (P : Finset (FinPlace E)) : Prop :=
  ∀ (ξ : ∀ i, GInf E (R.signs i)) (y : ∀ i, Gf E (R.Y i)) (k : ℕ) (hk : k+1 ≤ R.len),
    Odd (R.len - (k+1)) → ∀ w ∈ P, ∀ (γ : (R.grading (k+1) hk).besselGroup)
      (a : GInf E (R.signs (k+1))) (x : Gf E (R.Y (k+1))),
      (R.grading (k+1) hk).LatticeSplitsAt w x →
        R.unfoldStage ξ y k (by omega) (R.grading (k+1) hk) (γ.val * (a, x)) = 0

section Split

variable {U : ℕ → Type*} [∀ j, AddCommGroup (U j)] [∀ j, Module ℂ (U j)]

/-- A row whose even stages are given by the unrestricted pair evaluation
vanishes on split lattices. The coefficient identity is simultaneous in
all initial forms. No integrality condition occurs on the outer tuple. -/
theorem row_vanishes_at_split (P : Finset (FinPlace E))
    (src : U 0 → (R.grading 0 (Nat.zero_le _)).besselGroup → ℂ)
    (hsrc : ∀ φ, (R.grading 0 (Nat.zero_le _)).IsEquivariant (src φ))
    (L : ∀ j, (∀ k, Gf E (R.Y k)) → U j →ₗ[ℂ] U (j+1))
    (T : ∀ j, FinPlace E → Module.End ℂ (U j)) {n : ℕ} (hn : 0 < n)
    (ht : ∀ w ∈ P, T 0 w ^ n = 1)
    (hpair : ∀ (ξ : ∀ i, GInf E (R.signs i)) (y : ∀ i, Gf E (R.Y i))
      (k : ℕ) (hk : k+1 ≤ R.len), Odd (R.len - (k+1)) →
      ∀ (g : G E (1 : (R.X (k+1) ⊕ Unit) → ℤˣ)) (a : GInf E (R.signs (k+1)))
        (x : Gf E (R.Y (k+1))), ∃ c : U (k / 2 + 1) →ₗ[ℂ] ℂ, ∀ φ,
      (withSource R (src φ)).unfoldStage ξ y k (by change k ≤ R.len; omega)
          (R.grading (k+1) hk) ((R.grading (k+1) hk).inclX g * (a, x)) =
        c (chain L (update y (k+1) x) (k / 2 + 1) φ))
    (he : ∀ (k : ℕ), k+1 ≤ R.len → Odd (R.len - (k+1)) → ∀ w ∈ P,
      ∀ y j, j < k / 2 + 1 → ∀ v, L j y (T j w v) = T (j+1) w (L j y v))
    (hfix : ∀ (k : ℕ) (hk : k+1 ≤ R.len), Odd (R.len - (k+1)) → ∀ w ∈ P,
      ∀ y x, (R.grading (k+1) hk).LatticeSplitsAt w x → ∀ v,
        T (k / 2 + 1) w (L (k / 2) (update y (k+1) x) v) =
          L (k / 2) (update y (k+1) x) v)
    {φ : U 0} (hφ : φ ∈ source n (T 0) P) :
    (withSource R (src φ)).VanishesAtSplit P := by
  intro ξ y k hk ho w hw γ a x hsp
  let S := withSource R (src φ)
  let Y := R.grading (k+1) hk
  have hk' : k ≤ S.len := Nat.le_of_succ_le hk
  let W := fun δ : Y.besselGroup ↦ S.unfoldStage ξ y k hk' Y (δ.val * (a, x))
  have hw' : Y.IsEquivariant W := isEquivariant_unfoldStep
    (row_equivariant S ξ y (hsrc φ) k hk') (R.genericConst_eq k hk) (a, x)
  refine vanish_of_levi Y ho hw' ?_ γ
  intro g
  obtain ⟨c, hc⟩ := hpair ξ y k hk ho g a x
  exact (hc φ).trans (by rw [split_vanishing L T hn P w hw (ht w hw) (update y (k+1) x)
    (k / 2) (he k hk ho w hw _) (hfix k hk ho w hw y x hsp) hφ, map_zero])

end Split

/-- A split at the target fixes the moved datum before pair evaluation.
The only level input is invariance at the maximal compact of that place. -/
theorem split_fixes_moved_datum {ι ι' X : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] [Fintype X] [DecidableEq X]
    {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε}
    {V' : Space E ι' ε'} {Y' : Grading V' N X s}
    {w : FinPlace E} {x : Gf E ι'} (hsp : Y'.LatticeSplitsAt w x)
    (hw : star w ≠ w) {ν : unitary (𝔸f E)} (hi : ν.val ∈ Ô E)
    (hs : ∀ u : FinPlace E, u ≠ w → star u ≠ w → ν.val u = 1)
    (b : AutChar E) (Φ : (V.hom V').finitePart) (y : Gf E ι)
    (hfix : ∀ k ∈ maxCompactAt ι' w, liftWeilFin b (1, k) Φ = Φ) :
    liftWeilFin b (1, Y'.inclXFin (scalarFin X ν)) (liftWeilFin b (y, x) Φ) =
      liftWeilFin b (y, x) Φ :=
  translate_finite_fixed V V' b Φ y x _ (hfix _ (hsp.conj_scalarFin_mem hw hi hs))

/-- The two lattice bounds follow by induction, using a single witness of
a graded lattice at the preceding stage. The initial point enters only
in the base case. The defect idele β need not be a unit of the integers. -/
theorem bounded_of_frequency {P : Finset (FinPlace E)} {a π β : (𝔸f E)ˣ}
    (hπ : IsSplitSquarefree P R.N π)
    (hspan : ∀ k (hk : k ≤ R.len), (R.grading k hk).SpansLattice a π
      (divStar a ^ ((R.len-k+2) / 2)) β)
    (hv : ∀ k (hk : k ≤ R.len) (w : FinPlace E),
      v (algebraMap E (𝔸f E) (R.grading k hk).genericConst.val w) =
        v ((β⁻¹.val * (a.val * star a.val)) w))
    (hfreq : R.FrequencyBound a) (hs : R.VanishesAtSplit P) : R.Bounded := by
  intro ξ y hy k
  induction k using Nat.strongRec with
  | ind k ih =>
    intro hk g hg
    have hk₀ : k ≤ R.len := Nat.le_of_succ_le hk
    let Y := R.grading k hk₀
    let Y' := R.grading (k+1) hk
    obtain ⟨γ, hγ⟩ : ∃ γ : Y.besselGroup, R.unfoldStageOn ξ y k hk₀ γ *
        Y.constTermAtStringMap Y' (R.char k) (R.movedDatum ξ y k) γ.val g ≠ 0 :=
      exists_ne_zero_of_integral_ne_zero hg
    let p : G E (R.signs k) := γ.val * (ξ k, y k)
    have hprev : Y.HasBoundedOrbit 1 k p.2 := by
      cases k with
      | zero =>
        exact (hspan 0 _).hasBoundedOrbit_zero _ (snd_mem_besselFin _ γ⁻¹.2)
          (by simpa [p] using hy)
      | succ j =>
        exact ih j (Nat.lt_succ_self _) hk₀ p (left_ne_zero_of_mul hγ)
    obtain ⟨r, hr, hrGr, hrB⟩ := hprev
    have hterm : Y.constTermAtStringMap Y' (R.char k) (R.datum k) p g ≠ 0 := by
      simpa only [p, constTermAtStringMap, AnalyticRow.movedDatum, rep_apply_apply,
        Prod.mk_mul_mk, mul_one] using right_ne_zero_of_mul hγ
    have hshift := (hspan k hk₀).map_stringMapFin_latticePlus (hspan (k+1) hk) hπ
      (R.genericConst_eq k hk) (hv k hk₀)
    apply HasBoundedOrbit.of_forall
    intro t ht htGr
    have hmap := hfreq k hk p g hterm r hr hrGr t ht htGr
    have hlo := smul_latticeMinus_le_of_map_latticePlus (q := 1) (k := k)
      hshift.ge hrB.upper (by simpa only [star_one, one_div] using hmap)
    rcases (hspan (k+1) hk).hasLatticeBounds_or_latticeSplitsAt hπ
        (q := 1) (by simp) hlo with hgood | ⟨ho, w, hw, hsp⟩
    · exact hgood
    · let δ : Y'.besselGroup := ⟨(1, t), ht⟩
      exfalso
      apply hg
      simpa [δ] using hs ξ y k hk ho w hw δ⁻¹ g.1 (t * g.2) hsp

end Colmez.Seesaw
