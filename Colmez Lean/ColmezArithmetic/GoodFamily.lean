import ColmezArithmetic.GoodOrient

/-!
# A single family of oriented factors for all matrix cells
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

open Local.Fixed Local.Good MvPowerSeries MatrixCongruence

variable {I : Type} (e : I ≃ InfinitePlace s.L)

/-- The full collection of ordered pair restrictions. Both arguments
remain independent when the two labels are equal. -/
structure PairFamily where
  F : I × I → MvPowerSeries Bool ℂ_[p.val]
  properties : ∀ j, s.Bivariate M B p ι e j.1 j.2 (F j)
  axes : ∀ j, VanishingAxes (F j)

namespace PairFamily

variable {s M B p ι e} (A : s.PairFamily M B p ι e)
local notation "H₀" => Scales.boxes a.Q s.f x

abbrev Entry := Σ j, ↥(active (A.F j) H₀)

def ray (z : A.Entry) : s.Ray M B p ι e := ((A.properties z.1).orient z.2).choose

variable {σ : Type} [Finite σ] (Z : I → MvPowerSeries σ ℂ_[p.val])

omit [IsGalois ℚ K] in
theorem ray_value (z : A.Entry) :
    specialized (A.F z.1) H₀ (pairAt p z.1.1 z.1.2 Z) z.2 =
      (A.ray z).value H₀ (Z (A.ray z).source) (Z (A.ray z).other) :=
  ((A.properties z.1).orient z.2).choose_spec Z

variable [Fintype I]

def diagonal : Jet σ ℂ_[p.val] H₀ :=
  ∏ j, MatrixCongruence.jet H₀ ((A.F j).subst (pairAt p j.1 j.2 Z))

omit [IsGalois ℚ K] in
theorem compare (hz : ∀ i, (Z i).constantCoeff = 0)
    (hi : ∀ i, IntegralThrough (valRingCp p.val) H₀ (Z i)) :
    Compared (integralJets σ (valRingCp p.val) H₀) (A.diagonal Z)
      (∏ z : A.Entry, (A.ray z).value H₀ (Z (A.ray z).source) (Z (A.ray z).other)) := by
  rw [Fintype.prod_sigma]
  apply compared_prod
  intro j _
  have hh := jet_active (A.properties j).origin (A.axes j)
    (v := pairAt p j.1 j.2 Z) (H := H₀)
    (fun b => by cases b; exact hz _; exact hz _)
    (fun b => by cases b; exact hi _; exact hi _)
  refine hh.trans ⟨1,one_mem _,?_⟩
  rw [one_mul]
  exact prod_congr rfl (fun d _ => A.ray_value Z ⟨j,d⟩)

def numbered (z : Fin (Fintype.card A.Entry)) : s.Ray M B p ι e :=
  A.ray ((Fintype.equivFin A.Entry).symm z)

omit [IsGalois ℚ K] in
theorem numbered_compare (hz : ∀ i, (Z i).constantCoeff = 0)
    (hi : ∀ i, IntegralThrough (valRingCp p.val) H₀ (Z i)) :
    Compared (integralJets σ (valRingCp p.val) H₀) (A.diagonal Z)
      (∏ z, (A.numbered z).value H₀ (Z (A.numbered z).source) (Z (A.numbered z).other)) := by
  refine (A.compare Z hz hi).trans ⟨1,one_mem _,?_⟩
  rw [one_mul]
  symm
  exact Fintype.prod_equiv (Fintype.equivFin A.Entry).symm _ _ (fun _ => rfl)

end PairFamily
end Colmez.ChosenBottom.Stage
